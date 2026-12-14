(* Lean.ResolveName and slean-env/src/resolve_name.rs. Lexical names
   never enter the kernel. Keep local exports in persistent snapshots:
   a later export must not affect an earlier job that runs after it. *)
type opening =
  | Simple of string * string list
  | Explicit of string * string

type t = {
  module_name : string; private_imports : string list; auto : bool; verso : bool; gen_ctor_idx : bool;
  owner : string option; public : bool; expose : bool;
  prefixes : string list; opened : opening list;
  aliases : string list Env.Names.t; protected_self : string option;
  universes : string list; context : int option;
  variables : string list; included : string list; omitted : string list
}
let empty = {module_name="";private_imports=[];auto=true;verso=false;gen_ctor_idx=true;owner=None;public=true;expose=false;
             prefixes=[""];opened=[];aliases=Env.Names.empty;protected_self=None;
             universes=[];context=None;variables=[];included=[];omitted=[]}
let prefix s = List.hd s.prefixes
let enter s part = { s with prefixes = (prefix s ^ part ^ ".") :: s.prefixes }
let absolute name = String.starts_with ~prefix:"_root_." name
let strip name = String.sub name 7 (String.length name - 7)
let qualify s name = if absolute name then strip name else prefix s ^ name

(* Legacy files also have file-local private names. Keep owner for
   module-system export semantics, which do not apply to those files. *)
let private_name s name =
  let id = Option.value ~default:s.module_name s.owner in
  if id = "" then name else "_private." ^ id ^ ".0." ^ name

let local_aliases s n = Option.value ~default:[] (Env.Names.find_opt n s.aliases)
let export s (name,target) =
  let old = local_aliases s name in
  if List.mem target old then s else
  {s with aliases=Env.Names.add name (target::old) s.aliases}

(* Explicit opens also substitute a prefix, e.g. after opening a
   datatype under another name, that name can qualify a constructor. *)
let opened name ~simple ~explicit = function
  | Simple (p,except) -> if List.mem name except then [] else simple (p ^ name)
  | Explicit (id,target) ->
      if id=name then explicit target
      else if String.starts_with ~prefix:(id ^ ".") name then
        let k = String.length id in
        explicit (target ^ String.sub name k (String.length name-k))
      else []

let rank s reference name =
  let one n =
    let k = reference n in
    let hidden = private_name s n in
    if hidden = n then k else max k (reference hidden) in
  let qualified n =
    List.fold_left (fun k target -> max k (reference target)) (one n) (local_aliases s n) in
  if absolute name then one (strip name) else
  let k = List.fold_left (fun k p -> max k (qualified (p ^ name))) 0 s.prefixes in
  List.fold_left (fun k op ->
    List.fold_left max k (opened name ~simple:(fun n -> [qualified n]) ~explicit:(fun n -> [reference n]) op)) k s.opened

let namespaces s known id =
  let candidate n = if known n then Some n else None in
  if absolute id then Option.to_list (candidate (strip id)) else
  let nearest = List.find_map (fun p -> candidate (p ^ id)) s.prefixes in
  let opened = List.filter_map (function
    | Simple (p,except) when not (List.mem id except) -> candidate (p ^ id)
    | _ -> None) s.opened in
  List.sort_uniq String.compare (Option.to_list nearest @ opened)

let candidates ?env s exists name =
  let atomic = not (String.contains name '.') in
  let visible n = not atomic || match env with
    | None -> true | Some env -> not (Env.is_protected env n) in
  let aliases n =
    let imported = match env with None -> [] | Some env -> Env.aliases env n in
    List.filter (fun n -> exists n && visible n) (local_aliases s n @ imported) in
  let direct n =
    if exists n then [n] else
    let hidden = private_name s n in
    if hidden<>n && exists hidden then [hidden] else
    List.filter_map (fun p -> let key = p ^ n in if exists key then Some key else None)
      s.private_imports in
  let qualified n = List.filter visible (direct n) @ aliases n in
  let rec nearest = function
    | [] | [""] -> []
    | p::ps -> match qualified (p ^ name) with [] -> nearest ps | xs -> xs in
  if absolute name then direct (strip name) else
  let result = match nearest s.prefixes with
    | [] ->
        (* An exact dotted declaration precedes all open declarations.
           Root atomic names participate in overload resolution. *)
        let exact = direct name in
        if not atomic && exact<>[] then exact else
        let explicit n = if exists n then [n] else [] in
        let more = List.concat_map (opened name ~simple:qualified ~explicit) s.opened in
        exact @ more @ aliases name
    | xs -> xs in
  List.sort_uniq String.compare result

let resolve ?env s exists name =
  match candidates ?env s exists name with
  | [] -> None
  | [n] -> Some n
  | ns -> failwith ("ambiguous identifier " ^ name ^ " (" ^ String.concat ", " ns ^ ")")

let alternatives ~env s exists name = candidates ~env s exists name

let self s decl name =
  (s.protected_self<>Some decl || String.contains name '.') &&
  rank s (fun n -> if n = decl then 1 else 0) name <> 0

(* Quotation consults global declarations only. An imported unsafe name
   may be represented as data even though it has no checked body here. *)
let quoted env scope line id =
  let known s = match Env.find env s with
    | Some d -> d.line <= line
    | None -> Env.Names.mem s env.quote_only in
  match alternatives ~env scope known id with
  | [] -> failwith ("unknown constant " ^ id)
  | [name] -> name
  | _ -> failwith ("ambiguous identifier " ^ id)
