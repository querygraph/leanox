(* Single project, one JSON request per line. The coordinator serializes
   edits while each check shares a bounded domain budget across modules. *)
open Leanox

type request = Check | Reset | Eval of string * string list | Export

let decode line =
  match Yojson.Basic.from_string line with
  | `Assoc fields ->
      (match List.assoc_opt "op" fields with
       | Some (`String "check") -> Check
       | Some (`String "reset") -> Reset
       | Some (`String "export") -> Export
       | Some (`String "eval") ->
           let name = match List.assoc_opt "name" fields with
             | Some (`String s) -> s | _ -> failwith "eval requires a name" in
           let args = match List.assoc_opt "args" fields with
             | None -> []
             | Some (`List xs) -> List.map (function
                 | `Int n when n >= 0 -> string_of_int n
                 | `String s when s <> "" && String.for_all (function '0'..'9' -> true | _ -> false) s -> s
                 | _ -> failwith "expected natural arguments") xs
             | _ -> failwith "args must be an array" in
           Eval (name,args)
       | _ -> failwith "expected check, eval, export or reset")
  | _ -> failwith "expected JSON request object"


let run ~jobs ~fuel ~oracle ~no_axioms ~includes ~roots ?root ?prelude file =
  let session = Incremental.create ~jobs ~fuel ~no_axioms ~includes ~roots ?root ?prelude file in
  let request line =
    let start = Unix.gettimeofday () in
    match decode line with
    | Reset -> Incremental.reset session; ["ok",`Bool true]
    | (Check | Eval _ | Export) as op ->
        let emitted = ref [] in
        let validate_source = if oracle then Some (Frontend.compare_source ~jobs) else None in
        let validate _project env =
          if oracle || op = Export then Frontend.temp ".ndjson" (fun path ->
            Out_channel.with_open_bin path (fun oc -> Emit.write ~jobs oc env);
            if oracle then Frontend.replay path;
            if op = Export then emitted := ["ndjson",`String (In_channel.with_open_bin path In_channel.input_all)]) in
        let {Incremental.env;stats;_} = Incremental.check ?validate_source ~validate session in
        let result = match op with
          | Eval (name,args) -> ["value",`String (Kernel.evaluate ~fuel env name args)]
          | _ -> !emitted in
        ["ok",`Bool true; "files",`Int stats.files; "parsed",`Int stats.parsed;
         "commands",`Int stats.commands; "elaborated",`Int stats.elaborated;
         "declarations",`Int stats.declarations; "checked",`Int stats.checked;
         "axioms",`Int stats.axioms; "seconds",`Float (Unix.gettimeofday () -. start)] @ result
  in
  let error msg = ["ok",`Bool false;"error",`String msg] in
  let rec loop () = match In_channel.input_line stdin with
    | None -> ()
    | Some line ->
        let fields =
          try Sys.with_async_exns (fun () -> request line) with
          | Yojson.Json_error msg | Sys_error msg | Failure msg | Invalid_argument msg -> error msg
          | Unix.Unix_error (e,fn,path) ->
              error (Printf.sprintf "%s %s: %s" fn path (Unix.error_message e))
          | Stack_overflow -> error "stack exhausted"
          | End_of_file -> error "empty export"
          | Not_found -> error "unresolved reference" in
        print_endline (Yojson.Basic.to_string (`Assoc fields));
        loop ()
  in loop ()
