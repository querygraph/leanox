(* Probe independent source roots in one process. Reuse only the decoded
   binary graph. Even a failed source can leave a useful graph, but its
   local declarations and kernel verdicts never cross file boundaries. *)
open Leanox

let () =
  let jobs = ref 4 and includes = ref [] and paths = ref [] in
  Arg.parse ["-j",Arg.Set_int jobs,"N maximum domains";
             "-I",Arg.String (fun dir -> includes := dir :: !includes),"DIR compiled imports"]
    (fun path -> paths := path :: !paths) "probe_batch [-j N] [-I DIR] FILE.lean ...";
  if !jobs < 1 || !paths=[] then exit 2;
  let jobs = min !jobs Parallel.capacity and includes = List.rev !includes in
  let fuel = 500000 and failed = ref false in
  let build = Native.batch ~jobs ~fuel ~includes in
  List.iter (fun path ->
    let start = Unix.gettimeofday () and reused = ref false in
    let status,detail =
      try
        let project = Project.load ~jobs ~includes path in
        let env = build ~on_reuse:(fun () -> reused := true) project in
        let errors = Kernel.run ~jobs ~fuel env in
        match Iarray.find_opt Option.is_some errors with
        | None -> "native_accepted",""
        | Some (Some (decl,msg)) -> failed := true; "kernel_failure",decl.name ^ ": " ^ msg
        | Some None -> assert false
      with
      | Failure msg -> "diagnostic",msg
      | (Sys_error _ | Unix.Unix_error _ | Invalid_argument _ | Stack_overflow) as ex ->
          failed := true; "error",Printexc.to_string ex in
    let line = List.hd (String.split_on_char '\n' detail) in
    let row = `Assoc ["file",`String path;"status",`String status;"first_line",`String line;
                      "reused_imports",`Bool !reused;
                      "seconds",`Float (Unix.gettimeofday () -. start)] in
    print_endline (Yojson.Basic.to_string row)) (List.rev !paths);
  if !failed then exit 1
