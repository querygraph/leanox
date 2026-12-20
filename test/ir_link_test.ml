(* Every machine must see one immutable declaration, even when
   several domains ask for its body before any has decoded it. *)
open Leanox

let () =
  let dir = Sys.argv.(1) in
  let path = Filename.concat dir "Init/Prelude.ir" in
  let program = Ir_eval.link ~dirs:[dir ^ "/"] ~jobs:8 [path] in
  let m = Hashtbl.find program.modules "Init.Prelude" in
  let resolve = Ir.initializer_module program.modules in
  assert (resolve ["Init"; "Prelude"] = Some "Init.Prelude");
  assert (resolve ["Other"; "Init"; "Prelude"] = None);
  let packaged = Hashtbl.copy program.modules in
  Hashtbl.replace packaged m.module_name {m with package=Some "pkg"};
  let resolve = Ir.initializer_module packaged in
  assert (resolve ["pkg"; "Init"; "Prelude"] = Some "Init.Prelude");
  assert (resolve ["Other"; "Init"; "Prelude"] = None);
  assert (resolve ["Init"; "Prelude"] = None);
  assert (Iarray.length m.decls > 0);
  assert (List.assoc "Lean.IR.declMapExt" (Ir.entries path) = Iarray.length m.decls);
  let main = Filename.concat dir "Init/Prelude.olean" in
  let public = Ir.entries main in
  assert (List.assoc "Lean.exportAttr" public = List.length m.exports);
  assert (List.assoc "lean_name_mk_string" m.exports = "Lean.Name.mkStr");
  assert (List.assoc "lean_name_mk_numeral" m.exports = "Lean.Name.mkNum");
  let server = Ir.entries (main ^ ".server") in
  let private_ = Ir.entries (main ^ ".private") in
  assert (public <> server && server <> private_ && public <> private_);
  (* Distinct loads give different entries for equal names. Whichever
     module comes first must supply every lookup, including collisions. *)
  let second = fst (Ir.load ~dirs:[dir] path) in
  let check_first first last =
    let index = Ir_index.build [:first;last:] in
    Iarray.iter (fun e ->
      assert (Option.get (Ir_index.find_opt index (Ir.id e)) == e)) first.decls in
  check_first m second;
  check_first second m;
  assert (not (Ir_index.mem (Ir_index.build [::]) "missing"));
  let copies = Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 (fun _ ->
    Iarray.map (fun e ->
      let id = Ir.id e in
      assert (Ir_eval.compiled_in program id = Some m.module_name);
      Option.get (Ir_eval.compiled_decl program id)) m.decls) in
  Iarray.iteri (fun i entry ->
    let d = Ir.decode entry in
    assert (d.id = Ir.id entry);
    Iarray.iter (fun ds -> assert (Iarray.get ds i == d)) copies) m.decls;
  assert (Ir_eval.compiled_in program "No.such.function" = None)

(* The root is already in progress when an imported action asks for
   it again. The second branch must also skip the shared dependency. *)
let () =
  let modules = Hashtbl.create 4 and started = Hashtbl.create 4 in
  let add module_name imports inits =
    let md : Ir.t = {module_name; package=None; imports; inits; path=""; decls=[: :]; exports=[]} in
    Hashtbl.add modules module_name md in
  add "Base" [] ["counter",Some "seed"; "register",None];
  add "Left" ["Base"] ["left",None];
  add "Right" ["Base"] ["right",None];
  add "Main" ["Left";"Right"] ["main",None];
  let visit = Ir.iter_initializers ~modules ~started in
  let events = ref [] in
  let rec run ~decl ~action ~stores =
    events := (decl,action,stores)::!events;
    if action = "seed" then visit "Main" run in
  visit "Main" run;
  visit "Right" run;
  assert (List.rev !events = [
    "counter","seed",true; "register","register",false;
    "left","left",false; "right","right",false; "main","main",false]);

  (* A failed import must stop both its own actions and the parent
     before the next sibling starts. *)
  Hashtbl.clear started;
  events := [];
  let reject ~decl ~action ~stores =
    events := (decl,action,stores)::!events;
    if action = "seed" then raise Exit in
  (match visit "Main" reject with exception Exit -> () | () -> assert false);
  assert (!events = ["counter","seed",true])

(* The link cache gives the same modules as linking the files, maps a
   module only when a declaration is decoded, and is refused once a
   source changes or its own bytes do. *)
let () =
  let lib = Sys.argv.(1) in
  let tmp = Filename.temp_dir "leanox-link" "" in
  let dir = Filename.concat tmp "lib" and cache = Filename.concat tmp "cache" in
  Unix.mkdir dir 0o755; Unix.mkdir (Filename.concat dir "Init") 0o755;
  let copy rel =
    let text = In_channel.with_open_bin (Filename.concat lib rel) In_channel.input_all in
    Out_channel.with_open_bin (Filename.concat dir rel) (fun oc -> output_string oc text) in
  List.iter copy ["Init/Prelude.ir"; "Init/Prelude.ir.sig"; "Init/Prelude.olean"];
  Unix.putenv "LEANOX_CACHE" cache;
  let dirs = [dir] and roots = ["Init.Prelude"] in
  let file = Filename.concat cache (Ir_link.file_name roots dirs) in
  let linked = Ir.closure ~jobs:2 ~dirs roots in
  let first = Ir_link.closure ~jobs:2 ~dirs roots in
  assert (Sys.file_exists file);
  let cached = match Ir_link.read ~jobs:2 file roots dirs with Ok ms -> ms | Error e -> failwith e in
  let same (a:Ir.t) (b:Ir.t) =
    assert (a.path = b.path && a.module_name = b.module_name && a.package = b.package
            && a.imports = b.imports && a.exports = b.exports && a.inits = b.inits);
    assert (Iarray.length a.decls = Iarray.length b.decls);
    Iarray.iteri (fun i e ->
      let f = Iarray.get b.decls i in
      assert (Ir.id e = Ir.id f && Ir.address e = Ir.address f)) a.decls in
  Iarray.iteri (fun i m -> same m (Iarray.get first i); same m (Iarray.get cached i)) linked;
  let m = Iarray.get linked 0 and c = Iarray.get cached 0 in
  Iarray.iteri (fun i e -> assert (Ir.decode e = Ir.decode (Iarray.get c.decls i))) m.decls;
  let refused why = match Ir_link.read ~jobs:2 file roots dirs with
    | Ok _ -> failwith ("accepted a cache with " ^ why) | Error _ -> () in
  let later = Unix.time () +. 10. in
  Unix.utimes (Filename.concat dir "Init/Prelude.ir.sig") later later;
  refused "a changed source";
  ignore (Ir_link.closure ~jobs:2 ~dirs roots);
  assert (Result.is_ok (Ir_link.read ~jobs:2 file roots dirs));
  let fd = Unix.openfile file [O_RDWR] 0 in
  ignore (Unix.lseek fd 100 SEEK_SET);
  let b = Bytes.create 1 in
  ignore (Unix.read fd b 0 1);
  Bytes.set b 0 (Char.chr (Char.code (Bytes.get b 0) lxor 1));
  ignore (Unix.lseek fd 100 SEEK_SET);
  ignore (Unix.write fd b 0 1);
  Unix.close fd;
  refused "a corrupt body";
  (* Other builds' files for this closure: writing keeps the most
     recent one and removes the rest; other closures' files stay. *)
  let other name age =
    let path = Filename.concat cache name in
    Out_channel.with_open_bin path (fun oc -> output_string oc "x");
    let t = Unix.time () -. age in Unix.utimes path t t; path in
  let stem = String.sub (Filename.basename file) 0 (String.length "link-" + 32) in
  let newest = other (stem ^ "-" ^ String.make 32 'a' ^ ".ir-link") 100.
  and older = other (stem ^ "-" ^ String.make 32 'b' ^ ".ir-link") 200.
  and legacy = other (stem ^ ".ir-link") 300.
  and unrelated = other ("link-" ^ String.make 32 'c' ^ "-" ^ String.make 32 'd' ^ ".ir-link") 400. in
  Cache_io.sweep ~keep:1 file ~same:(fun f ->
    String.starts_with ~prefix:stem f && Filename.check_suffix f ".ir-link");
  assert (Sys.file_exists file && Sys.file_exists newest && Sys.file_exists unrelated);
  assert (not (Sys.file_exists older) && not (Sys.file_exists legacy));
  print_endline "link cache: valid, refused when changed, other builds swept"
