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
  assert (a.cases = b.cases && a.matchers = b.matchers && a.shapes = b.shapes && a.known = b.known);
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

(* Pad records to block boundaries. The direct path retains unused rows.
   Swap ids or repeat row zero, once in the same batch and once in
   the next. Vary field order so the boundary probe must use JSON. *)
let () =
  let run jobs change =
    temporary (fun oc ->
      for i = 0 to 65 do
        let id = match change with
          | `Swap j when i = j -> i + 1
          | `Swap j when i = j + 1 -> i - 1
          | `Repeat j when i = j -> 0
          | _ -> i in
        let row = if i mod 2 = 0 then Printf.sprintf {|{"sort":0,"ie":%d}|} id
                  else Printf.sprintf {|{"ie":%d,"sort":0}|} id in
        (* Increasing first ids can still leave two owners for id 1. *)
        let row = if change = `Overlap && i = 0 then row ^ "\n" ^ {|{"ie":1,"sort":0}|}
                  else row in
        output_string oc row;
        output_string oc (String.make (Record_stream.block_size - String.length row - 1) ' ');
        output_char oc '\n'
      done;
      output_string oc {|{"in":1,"str":{"pre":0,"str":"A"}}
{"axiom":{"name":1,"type":0,"levelParams":[]}}|}) (fun path ->
        let load direct =
          match Export_store.file ~direct ~jobs path with
          | input -> Ok (Export_store.store input).terms
          | exception Failure message -> Error message in
        let actual = load true in
        match change with
        | `Ordered -> assert (actual = Ok 66)
        | `Swap _ -> assert (actual = load false && actual = Ok 1)
        | `Repeat _ | `Overlap ->
            let id = if change = `Overlap then 1 else 0 in
            let suffix = Printf.sprintf "duplicate expression id %d" id in
            assert (actual = load false);
            match actual with
            | Error s when String.ends_with ~suffix s -> ()
            | _ -> failwith "duplicate expression not diagnosed") in
  List.iter (fun jobs ->
    List.iter (run jobs) [`Overlap; `Repeat 1; `Repeat 64; `Swap 1; `Swap 63; `Ordered]) [1;2;8]

(* Many blocks of random open terms, most of which refer to terms just
   before them, so into blocks that other workers write meanwhile. What
   is known of a term must be what follows from its parts, and its first
   copy must be a copy: made alike from the same first copies, whose
   variables are read in the same order. *)
let () =
  let count = 120_000 in
  let random = Random.State.make [|12|] in
  let upto n = Random.State.int random n in
  temporary (fun oc ->
    output_string oc {|{"in":1,"str":{"pre":0,"str":"A"}}
{"ie":0,"sort":0}
|};
    for i = 1 to 40 do Printf.fprintf oc "{\"ie\":%d,\"bvar\":%d}\n" i (i - 1) done;
    for i = 41 to count - 1 do
      let part () = match upto 4 with
        | 0 -> upto 41
        | 1 -> upto i
        | _ -> Int.max 0 (i - 1 - upto 20000) in
      let a = part () and b = part () in
      match upto 4 with
      | 0 -> Printf.fprintf oc {|{"ie":%d,"lam":{"binderInfo":"default","body":%d,"name":1,"type":%d}}
|} i a b
      | 1 -> Printf.fprintf oc {|{"ie":%d,"proj":{"idx":%d,"struct":%d,"typeName":1}}
|} i (upto 2) a
      | _ -> Printf.fprintf oc {|{"app":{"arg":%d,"fn":%d},"ie":%d}
|} a b i
    done;
    output_string oc {|{"axiom":{"levelParams":[],"name":1,"type":0}}
|}) (fun path ->
    List.iter (fun jobs ->
      let s = Export_store.store (Export_store.file ~direct:true ~jobs path) in
      assert (s.terms = count);   (* no unused term is left out: read in one pass *)
      let word i k = Ints.get s.nodes (Store.width * i + k) in
      let copies = ref 0 in
      for i = 0 to count - 1 do
        let k = word i 0 land 15 and x = word i 1 and y = word i 2 and z = word i 3 in
        let same (n : Store_node.t) =
          assert (word i 0 land lnot 32 = n.#kind lor n.#flags && z = n.#z && Store.support word i = n.#support) in
        if k = Store.app then same (Store_node.app word x y)
        else if k = Store.lam then same (Store_node.binder word k x y)
        else if k = Store.proj then same (Store_node.proj word x y z);
        let first = word i 5 in
        if k <> Store.bound && first <> i then begin
          incr copies;
          let parts j = if k = Store.proj then [word j 3] else [word j 1; word j 2] in
          (* The bits of a part's set, by their places in the whole's. *)
          let reads j = List.mapi (fun at p ->
            let set = Store.support word p in
            let own = if k = Store.lam && at = 1 then set land 1 else 0 in
            let set = if k = Store.lam && at = 1 then Store.under set else set in
            assert (set land Store.beyond = 0);
            let places = ref [] and place = ref 0 in
            for b = 0 to Store.near - 1 do
              if Store.support word j land (1 lsl b) <> 0 then begin
                if set land (1 lsl b) <> 0 then places := !place :: !places;
                incr place
              end
            done;
            own,!places) (parts j) in
          assert (word first 0 land 15 = k);
          assert (k <> Store.proj || word first 2 = y);
          assert (List.map (fun p -> word p 5) (parts first) = List.map (fun p -> word p 5) (parts i));
          assert (reads first = reads i)
        end
      done;
      assert (!copies > 1000)) [1;8])

(* Names over many blocks, each with a random earlier one before it, and
   with every kind of part: plain, a number, outside ASCII, spelled in «»,
   or written with an escape, which only the general decoder reads. One
   pass must spell them as the graph reader does, and what is not
   regular must end the same way in both. *)
let () =
  let count = 30_000 in
  let run jobs change =
    let random = Random.State.make [|7|] in
    temporary (fun oc ->
      (* Only one pass keeps the second term, which nothing uses. *)
      output_string oc "{\"ie\":0,\"sort\":0}\n{\"bvar\":0,\"ie\":1}\n";
      for i = 1 to count do
        let id = if change = `Swap && i >= 20_000 && i <= 20_001 then 40_001 - i else i in
        let prefix = match change with
          | `Later when i = 25_000 -> i + 1
          | `Itself when i = 25_000 -> i
          | _ -> Random.State.int random i in
        let str part = Printf.fprintf oc {|{"in":%d,"str":{"pre":%d,"str":"%s"}}
|} id prefix part in
        (match i mod 5 with
         | 0 -> Printf.fprintf oc {|{"in":%d,"num":{"i":%d,"pre":%d}}
|} id (i * 1_000_003) prefix
         | 1 -> str (Printf.sprintf "αβ%d" i)
         | 2 -> str (Printf.sprintf "%d.x" i)
         | 3 -> str (Printf.sprintf "\\u0061%d" i)
         | _ -> str (Printf.sprintf "a%d" i));
        if i mod 7 = 0 then
          Printf.fprintf oc {|{"axiom":{"levelParams":[],"name":%d,"type":0}}
|} (if change = `Undefined && i = 21_000 then i + 1 else i)
      done) (fun path ->
        let load direct = match Export_store.file ~direct ~jobs path with
          | input ->
              let s = Export_store.store input in
              assert (s.terms = if direct && change = `Regular then 2 else 1);
              Ok (List.sort compare (Hashtbl.fold (fun name i all -> (i,name) :: all) s.ids []))
          | exception Failure message -> Error message in
        let actual = load true in
        assert (actual = load false);
        match change,actual with
        | `Regular,Ok names -> assert (List.length names = count / 7)
        | `Swap,Ok _ | (`Later | `Itself | `Undefined),Error _ -> ()
        | _ -> failwith "irregular names") in
  List.iter (fun jobs ->
    List.iter (run jobs) [`Regular; `Swap; `Later; `Itself; `Undefined]) [1;8]

(* Terms that name constants declared before them, after them or never.
   One pass keeps few of their latest lines: each declaration must be
   told the same by them as by all lines, of any term before it. *)
let () =
  let random = Random.State.make [|23|] in
  let upto n = Random.State.int random n in
  for round = 1 to 60 do
    let names = 40 and declared = ref [] and terms = ref 0 and line = ref 0 in
    let ahead = if round mod 2 = 0 then 3 else names in
    temporary (fun oc ->
      let put s = output_string oc s; output_char oc '\n'; incr line in
      put {|{"in":1,"str":{"pre":0,"str":"Nat"}}|};
      for i = 2 to names + 1 do
        put (Printf.sprintf {|{"in":%d,"str":{"pre":0,"str":"c%d"}}|} i i)
      done;
      let term s = put (Printf.sprintf {|{%s,"ie":%d}|} s !terms); incr terms in
      term {|"sort":0|};
      for next = 1 to names - 2 do
        for _ = 1 to upto 60 do
          let part () = Int.max 0 (!terms - 1 - upto (if upto 3 = 0 then !terms else 5)) in
          match upto 8 with
          | 0 -> term (Printf.sprintf {|"const":{"name":%d,"us":[]}|}
                         (Int.min (names + 1) (Int.max 1 (next - 3 + upto (3 + ahead)))))
          | 1 when next > names / 2 || round mod 3 = 0 -> term {|"natVal":"7"|}
          | 2 -> term (Printf.sprintf {|"proj":{"idx":0,"struct":%d,"typeName":%d}|} (part ())
                         (Int.min (names + 1) (next + upto 3)))
          | 3 -> term (Printf.sprintf {|"lam":{"binderInfo":"default","body":%d,"name":1,"type":%d}|}
                         (part ()) (part ()))
          | _ -> term (Printf.sprintf {|"app":{"arg":%d,"fn":%d}|} (part ()) (part ()))
        done;
        put (Printf.sprintf {|{"axiom":{"levelParams":[],"name":%d,"type":0}}|} next);
        declared := (!line,!terms) :: !declared
      done) (fun path ->
      let s = Export_store.store (Export_store.file ~direct:true ~jobs:(1 + round mod 4) path) in
      assert (s.terms = !terms);
      let line i = if i < 0 then Store.line_word max_int else Store.line_word s.decls.(i).line in
      let nat = line (Option.value ~default:(-1) (Hashtbl.find_opt s.ids "Nat")) in
      let all = Array.make s.terms 0 and hidden = ref 0 in
      for i = 0 to s.terms - 1 do
        let word k = Ints.get s.nodes (Store.width * i + k) in
        let k = word 0 land 15 in
        all.(i) <-
          if k = Store.const then line (word 1)
          else if k = Store.app || k = Store.lam then Int.max all.(word 1) all.(word 2)
          else if k = Store.proj then Int.max (line (word 1)) all.(word 3)
          else if k = Store.nat then nat else 0
      done;
      List.iter (fun (line,terms) ->
        for i = 0 to terms - 1 do
          let kept = Ints.get s.latest i in
          if all.(i) >= line then incr hidden;
          assert (kept = all.(i) || all.(i) < line && kept < line)
        done) !declared;
      assert (!hidden > 0))
  done

(* [Copies.among] against its definition, one variable at a time. *)
let () =
  let random = Random.State.make [|41|] in
  for _ = 1 to 100_000 do
    let some = Random.State.bits random and all = Random.State.bits random in
    let at = ref 0 and r = ref 0 in
    for i = 0 to 29 do
      if all land (1 lsl i) <> 0 then begin
        if some land (1 lsl i) <> 0 then r := !r lor (1 lsl !at);
        incr at
      end
    done;
    if Copies.among some all <> !r then failwith "places among variables"
  done
