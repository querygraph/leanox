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

let decision = function
  | `List [`String "denied"] -> Denied
  | `List [`String "granted"; r; n] -> Granted (request r, nat n)
  | _ -> invalid "Decision"

let ticket = function
  | `List [`String "none"] -> None
  | `List [`String "some"; n] -> Some (nat n)
  | _ -> invalid "Option Nat"

let rec rule = function
  | `List [`String "single"; r] -> Single (request r)
  | `List [`String "both"; a; b] -> Both (rule a, rule b)
  | _ -> invalid "Rule"

let agrees (row : Yojson.Safe.t) =
  let int n = Z.to_int (nat n) in
  match row with
  | `List [`String "grant"; `List [n;limit]; out] ->
      Quota.lean_grant (int n) (int limit) = int out
  | `List [`String "Access.canEdit"; `List [r]; `Bool out] ->
      lean_canEdit (request r) = out
  | `List [`String "Access.review"; `List [r;n]; out] ->
      lean_review (request r) (nat n) = decision out
  | `List [`String "Access.approvedTicket"; `List [r;n]; out] ->
      lean_approvedTicket (request r) (ticket n) = ticket out
  | `List [`String "Access.permits"; `List [tree]; `Bool out] ->
      lean_permits (rule tree) = out
  | `List [`String "Access.requireEditor"; `List [tree;r]; out] ->
      lean_requireEditor (rule tree) (request r) = rule out
  | _ -> invalid "a known export, its arguments and its result"

let () =
  let rows = In_channel.input_lines stdin in
  if rows = [] then failwith "empty verified module fixture";
  List.iteri (fun i line ->
    match agrees (Yojson.Safe.from_string line) with
    | true -> ()
    | false -> failwith (Printf.sprintf "wrong result on line %d: %s" (i+1) line)
    | exception exn -> failwith (Printf.sprintf "line %d: %s" (i+1) (Printexc.to_string exn))) rows
