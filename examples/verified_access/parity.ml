(* Shared value tests for the generated public API. The fixture format
   in VERIFIED-MODULES.md is independent of either compiler's runtime. *)
open Policies
open Access

let invalid shape = failwith ("expected " ^ shape)

let nat = function
  | `String n when n <> "" && (n = "0" || n.[0] <> '0') &&
                   String.for_all (function '0'..'9' -> true | _ -> false) n ->
      Z.of_string n
  | _ -> invalid "a decimal natural"

let request = function
  | `List [`String role; `Bool lean_locked] ->
      let lean_role = match role with
        | "reader" -> Reader | "editor" -> Editor | _ -> invalid "Role" in
      {lean_role; lean_locked}
  | _ -> invalid "Request"

let ticket = function
  | `List [`String "none"] -> None
  | `List [`String "some"; n] -> Some (nat n)
  | _ -> invalid "Option Nat"

let rec rule = function
  | `List [`String "single"; r] -> Single (request r)
  | `List [`String "both"; a; b] -> Both (rule a, rule b)
  | _ -> invalid "Rule"

let number n = `String (Z.to_string n)
let record {lean_role; lean_locked} =
  let name = match lean_role with Reader -> "reader" | Editor -> "editor" in
  `List [`String name; `Bool lean_locked]

let decision = function
  | Denied -> `List [`String "denied"]
  | Granted (r,n) -> `List [`String "granted"; record r; number n]

let rec tree = function
  | Single r -> `List [`String "single"; record r]
  | Both (a,b) -> `List [`String "both"; tree a; tree b]

let call (row : Yojson.Safe.t) : Yojson.Safe.t =
  match row with
  | `List [`String "grant"; `List [n;limit]] ->
      let int v = Z.to_int (nat v) in
      `String (string_of_int (Quota.lean_grant (int n) (int limit)))
  | `List [`String "Access.canEdit"; `List [r]] ->
      `Bool (lean_canEdit (request r))
  | `List [`String "Access.review"; `List [r;n]] ->
      decision (lean_review (request r) (nat n))
  | `List [`String "Access.approvedTicket"; `List [r;n]] ->
      (match lean_approvedTicket (request r) (ticket n) with
       | None -> `List [`String "none"]
       | Some n -> `List [`String "some"; number n])
  | `List [`String "Access.permits"; `List [t]] ->
      `Bool (lean_permits (rule t))
  | `List [`String "Access.requireEditor"; `List [t;r]] ->
      tree (lean_requireEditor (rule t) (request r))
  | _ -> invalid "a known export and its arguments"

let () =
  In_channel.input_lines stdin |> List.iteri (fun i line ->
    match call (Yojson.Safe.from_string line) with
    | result -> print_endline (Yojson.Safe.to_string result)
    | exception exn -> failwith (Printf.sprintf "line %d: %s" (i+1) (Printexc.to_string exn)))
