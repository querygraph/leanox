(* State that must agree after a normal return, failed probe or reset. *)
open Leanox
open Env
open Term

let fuel = 100_000

let store =
  let a = arena ~shared:true in
  let mk = make a in
  let prop = mk (Sort Zero) and u = mk (Sort (Succ Zero)) and x = mk (Bound 0) in
  let app f t = mk (App (f,t)) in
  let id = mk (Lam (u,x)) in
  let rec nest n body = if n = 0 then body else nest (n-1) (app id body) in
  (* Deliberately ill typed, as a later declaration can be after a
     negative inductive occurrence. Only the evaluator sees this. *)
  let self = mk (Lam (u,app x x)) in
  let d name line ty = signature ~name ~line ~params:[] ty in
  Store.of_env (of_list ~last_id:a.next [
    d "finite" 1 (nest (2 * Nbe.deep) prop);
    d "cycle" 2 (app self self)])

let decl name = store.decls.(Hashtbl.find store.ids name)

let () =
  let open Nbe in
  let w = create store in
  let begin_ () = start w ~fuel (decl "finite") in
  begin_ ();
  let ty = mk_sort w 0 and other = mk_sort w (lsucc w 0) in
  let a = open_local w ty in
  let b = open_local w other in
  let c = open_local w ty in
  if a = c || type_of w c <> ty || type_of w b <> other then failwith "local identity";
  (match close_local w b with
   | exception Failure _ -> ()
   | () -> failwith "out-of-order close");
  close_local w c;
  close_local w b;
  let abort () =
    if open_local w ty <> c then failwith "unrelated binder changed rank";
    ignore (open_local w other);
    tick w; true in
  if attempt w 0 abort <> -1 then failwith "probe escaped budget";
  if open_local w other <> b || open_local w ty <> c then failwith "probe left locals open";
  close_local w c;
  close_local w b;
  close_local w a;
  let locals = Array.init 20_000 (fun _ -> open_local w ty) in
  Array.iteri (fun i v ->
    if i > 0 && v = locals.(i-1) then failwith "aliased locals") locals;
  begin_ ();
  if open_local w ty <> a then failwith "declaration retained a local";
  reset w;
  begin_ ();
  let t = mk_sort w 0 in
  if vb w (open_local w t) <> 0 then failwith "session retained a local"

let () =
  let open Nbe in
  let w = create store in
  let evaluate name = eval w (decl name).ty 0 0 in
  start w ~fuel (decl "cycle");
  let probe () = ignore (evaluate "cycle"); true in
  if attempt w 10_000 probe <> -1 then failwith "cyclic probe decided conversion";
  if get_sp w <> 0 || Ids.length w.active <> 0 then failwith "probe retained a call";
  (* Many nested identity applications visit the same key successively.
     Only re-entry before its previous evaluation finishes is a cycle. *)
  if evaluate "finite" <> mk_sort w 0 then failwith "finite beta reduction";
  (match evaluate "cycle" with
   | exception Failure msg when msg = "cyclic beta reduction" -> ()
   | _ -> failwith "missing cycle diagnostic");
  reset w;
  start w ~fuel (decl "finite");
  if evaluate "finite" <> mk_sort w 0 then failwith "failed call leaked into next session"

(* One field of an instance is evaluated, and not the others. Here the
   second field never ends, so whoever evaluates it fails. *)
let field_test edition =
  let a = arena ~shared:true in
  let mk = make a in
  let u = mk (Sort (Succ Zero)) and prop = mk (Sort Zero) and x i = mk (Bound i) in
  let app f t = mk (App (f,t)) and lam b = mk (Lam (u,b)) and pi t b = mk (Pi (t,b)) in
  let const s = mk (Const (s,[])) in
  let self = lam (app (x 0) (x 0)) in
  let endless = app self self and id = lam (x 0) in
  let decls = Dynarray.create () in
  let add ?(line = Dynarray.length decls + 1) name ty kind =
    Dynarray.add_last decls { (signature ~name ~line ~params:[] ty) with kind } in
  let pair = const "Pair" in
  add "Pair" u (Inductive { params = 0; indices = 0; ctors = ["Pair.mk"]; recursive = false;
    all = ["Pair"]; nested = 0; features = Edition.(match edition with
      | Lean_4_37 -> Reflexive false
      | Lean_4_38 -> Declared { impredicative = false; k = false; projections = true;
                                eta = true; large_elim = true }) });
  add ~line:1 "Pair.mk" (pi u (pi u pair))
    (Constructor { parent = "Pair"; index = 0; params = 0; fields = 2; annotated = [] });
  let defn name body = add name prop (Definition (1,body)) in
  let get i s = mk (Proj ("Pair",i,s)) in
  let pair_of f g = app (app (const "Pair.mk") f) g in
  defn "fst" (mk (Lam (pair,get 0 (x 0))));
  (* The structure is the first of two arguments here. *)
  defn "fst'" (mk (Lam (pair,lam (get 0 (x 1)))));
  defn "inst" (pair_of id endless);
  defn "swapped" (pair_of endless id);
  (* An instance with arguments, which its fields read. *)
  defn "made" (lam (lam (pair_of (x 1) endless)));
  defn "through" (const "inst");
  add "opaque" pair Axiom;
  let queries = Dynarray.create () in
  let query name t = Dynarray.add_last queries name; add name t Axiom in
  let c = const in
  query "field" (get 0 (c "inst"));
  query "extra" (app (get 0 (c "inst")) prop);
  query "arguments" (get 0 (app (app (c "made") prop) u));
  query "followed" (get 0 (c "through"));
  query "getter" (app (c "fst") (c "inst"));
  query "getter, extra" (app (app (c "fst") (c "inst")) prop);
  query "getter, place" (app (app (c "fst'") (app (app (c "made") prop) u)) u);
  query "stuck" (app (c "fst") (c "opaque"));
  query "stuck projection" (get 0 (c "opaque"));
  query "endless" (get 0 (c "swapped"));
  let store = Store.of_env (of_list ~edition ~last_id:a.next (Dynarray.to_list decls)) in
  let find name = Hashtbl.find store.ids name in
  (match store.shapes.(find "fst'"), store.shapes.(find "made"), store.shapes.(find "through") with
   | Some (Store.Getter { arity = 2; index = 0; from = 0; _ }), Some (Store.Maker { arity = 2; _ }), None -> ()
   | _ -> failwith "definition shapes");
  let open Nbe in
  let w = create store in
  let value name =
    start w ~fuel store.decls.(find name);
    w.limit <- max_int;
    whnf w (eval w store.decls.(find name).ty 0 0) in
  let sort name l = if value name <> mk_sort w l then failwith (name ^ " has another value") in
  let same p q = if value p <> value q then failwith (p ^ " and " ^ q ^ " differ") in
  let lazily name check = match check () with
    | () -> ()
    | exception Failure msg -> failwith (name ^ ": " ^ msg) in
  if tag w (value "field") <> vlam then failwith "the field is a function";
  lazily "extra" (fun () -> sort "extra" 0);
  lazily "arguments" (fun () -> sort "arguments" 0);
  lazily "followed" (fun () -> same "followed" "field");
  if edition = Edition.Lean_4_38 then begin
    lazily "getter" (fun () -> same "getter" "field");
    lazily "getter, extra" (fun () -> sort "getter, extra" 0);
    lazily "getter, place" (fun () -> sort "getter, place" 0)
  end;
  let stuck = value "stuck" in
  if tag w stuck <> vproj || stuck <> value "stuck projection" then failwith "a stuck getter";
  match value "endless" with
  | exception Failure msg when msg = "cyclic beta reduction" -> reset w; sort "extra" 0
  | _ -> failwith "the field that never ends was not evaluated"

let () = List.iter field_test Edition.[Lean_4_37; Lean_4_38]

(* No value finds what an earlier one with its number was told. *)
let () =
  let open Nbe in
  let w = create store in
  let clean () =
    for p = val_width * get_nvals w to Ints.length w.vals - 1 do
      if Ints.get w.vals p <> -1 then failwith "a fact without its value"
    done in
  let fill n =
    start w ~fuel (decl "finite");
    let ty = mk_sort w 0 in
    for _ = 1 to n do ignore (whnf w (mk_app w (open_local w ty) ty)) done in
  clean (); fill 10; clean (); fill 20_000; clean ();
  reset w; clean (); fill 100; clean ()
