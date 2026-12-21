(* Compare both targets of the export reader, including the syntax a
   checker may request on demand and every word visible to evaluation. *)
open Leanox

let compare_file jobs path =
  let env = Export.file ~jobs path and input = Export_store.file ~direct:false ~jobs path in
  let a = Store.of_env env and b = Export_store.store input in
  let words n a b =
    for i = 0 to n-1 do
      if Ints.get a i <> Ints.get b i then failwith (Printf.sprintf "%s word %d" path i)
    done in
  assert (a.terms = b.terms);
  words (Store.width * a.terms) a.nodes b.nodes;
  words a.terms a.latest b.latest;
  assert (a.levels = b.levels && a.lists = b.lists && a.params = b.params);
  assert (a.nats = b.nats && a.strs = b.strs);
  assert (a.decls = b.decls && a.order = b.order && a.proofs = b.proofs);
  assert (a.cases = b.cases && a.matchers = b.matchers && a.known = b.known);
  let view,decl = Export_store.syntax input in
  Iarray.iteri (fun i (d : Env.decl) ->
    let e = decl i in
    assert (Option.get (Env.find view d.name) == e);
    assert (d.name = e.name && d.params = e.params && d.line = e.line);
    assert (Term.same d.ty e.ty && Env.same_kind d.kind e.kind)) env.decls;
  let fuel = 500000 in
  let ordinary = Kernel.run ~jobs ~fuel env |> Iarray.map (Option.map snd) in
  assert (ordinary = Kernel.run_graph ~jobs ~fuel input);
  (* The one-pass reader writes every term in file order: the same
     declarations, the same verdicts. *)
  let direct = Export_store.file ~direct:true ~jobs path in
  let c = Export_store.store direct in
  (* Universe parameters are numbered as the reader meets them: compare
     their names. *)
  let named (s : Store.t) = Array.map (fun (d : Store.decl) ->
    d.name,Array.map (fun p -> s.params.(p)) d.params,d.line) s.decls in
  assert (named c = named a);
  assert (ordinary = Kernel.run_graph ~jobs ~fuel direct)

let temporary write f =
  let path = Filename.temp_file "export" ".ndjson" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    Out_channel.with_open_bin path write;
    f path)

let () =
  List.iter (fun jobs ->
    Sys.readdir "data" |> Array.iter (fun file ->
      if Filename.check_suffix file ".ndjson" then compare_file jobs ("data/" ^ file));
    (* Metadata aliases the sparse id. An unreachable, oversized index
       must never be narrowed or change which declarations are checked. *)
    temporary (fun oc ->
      output_string oc {|{"in":9,"str":{"pre":0,"str":"A"}}
{"ie":9999999999,"sort":0}
{"ie":0,"mdata":{"expr":9999999999}}
|};
      for i = 1 to 8193 do
        Printf.fprintf oc {|{"ie":%d,"bvar":4294967296}
|} i
      done;
      output_string oc {|{"ie":8194,"forallE":{"body":0,"name":9,"type":9999999999}}
{"axiom":{"name":9,"type":8194,"levelParams":[]}}|})
      (compare_file jobs);
    (* An alias ends a nonempty one-based prefix. Fill one page after
       the alias, then refer to it, the prefix and an out-of-order id. *)
    temporary (fun oc ->
      output_string oc {|{"in":1,"str":{"pre":0,"str":"A"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"mdata":{"expr":0}}
|};
      for i = 3 to 4098 do
        Printf.fprintf oc "{\"ie\":%d,\"bvar\":%d}\n" i i
      done;
      output_string oc {|{"ie":4100,"forallE":{"body":2,"name":1,"type":0}}
{"ie":4099,"forallE":{"body":4100,"name":1,"type":2}}
{"axiom":{"name":1,"type":4099,"levelParams":[]}}|})
      (compare_file jobs);
    temporary (fun oc ->
      output_string oc {|{"in":1,"str":{"pre":0,"str":"A"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0,"levelParams":[]}}
{"axiom":{"name":1,"type":0,"levelParams":[]}}|})
      (fun path -> match Export_store.file ~jobs path with
        | exception Failure s when s = "duplicate declaration A" -> ()
        | _ -> failwith "duplicate declaration not diagnosed")) [1;8]
