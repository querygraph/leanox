(* Give the largest declarations to individual workers first. The
   remainder stays in module order, so a worker checking a run of
   neighbours benefits from what it has already inferred. *)
type job = { weight : int; position : int }

(* The first job to evict is the lightest, breaking ties in favour of
   keeping the earlier declaration. *)
module Candidates = Pqueue.MakeMin (struct
  type t = job
  let compare a b =
    let c = Int.compare a.weight b.weight in
    if c <> 0 then c else Int.compare b.position a.position
end)

type plan = { singles : int; items : int array; place : int array }

let spread n weight =
  let singles = min n 512 in
  let top = Candidates.create () in
  for position = 0 to n - 1 do
    let weight = weight position in
    if position < singles then Candidates.add top {weight; position}
    else if weight > (Candidates.get_min_elt top).weight then begin
      Candidates.remove_min top;
      Candidates.add top {weight; position}
    end
  done;
  (* The inverse permutation both marks selected jobs and puts the
     results back into declaration order after the workers join. *)
  let items = Array.make n 0 and place = Array.make n (-1) in
  let put k i = items.(k) <- i; place.(i) <- k in
  for k = singles - 1 downto 0 do
    put k (Candidates.get_min_elt top).position;
    Candidates.remove_min top
  done;
  let next = ref singles in
  for i = 0 to n - 1 do
    if place.(i) < 0 then (put !next i; incr next)
  done;
  {singles; items; place}

let for_store (s : Store.t) =
  spread (Array.length s.order) (fun i ->
    let d = s.decls.(s.order.(i)) in
    match d.kind with
    | Store.Defn {value; _} | Opaque value -> abs (value - d.ty)
    | Thm p -> s.proofs.(p).size
    | _ -> 0)

let dispatch ~jobs plan n check =
  match plan with
  | None -> Parallel.init_near_indexed ~jobs ~singles:n ~grain:1 n check
  | Some {singles; items; place} ->
      let results = Parallel.init_near_indexed ~jobs ~singles ~grain:64 n
          (fun worker k -> check worker items.(k)) in
      Iarray.init n (fun i -> Iarray.get results place.(i))

(* The two checkers share the timing path. A normal run does no timing. *)
let slowest = Option.bind (Sys.getenv_opt "LEANOX_SLOWEST") int_of_string_opt

let run ~jobs ?plan ?is_block ~name n check =
  match slowest with
  | None -> dispatch ~jobs plan n check
  | Some count ->
      let timed = dispatch ~jobs plan n (fun worker i ->
        let start = Unix.gettimeofday () in
        let result = check worker i in
        result,Unix.gettimeofday () -. start) in
      let total = Iarray.fold_left (fun acc (_,t) -> acc +. t) 0. timed in
      Printf.eprintf "kernel time summed over declarations: %.2fs\n" total;
      Option.iter (fun is_block ->
        let blocks = ref 0. in
        Iarray.iteri (fun i (_,t) -> if is_block i then blocks := !blocks +. t) timed;
        Printf.eprintf "of which inductive blocks and quotients: %.2fs\n" !blocks) is_block;
      let ranked = List.mapi (fun i (_,t) -> t,name i) (Iarray.to_list timed)
        |> List.sort (fun (a,_) (b,_) -> Float.compare b a) in
      let shown = ref 0. in
      List.iteri (fun i (t,label) -> if i < count then begin
        shown := !shown +. t;
        Printf.eprintf "%10.6fs  %s\n" t label
      end) ranked;
      let percent = if total = 0. then 0. else 100. *. !shown /. total in
      Printf.eprintf "these %d declarations: %.2fs (%.0f%%)\n" count !shown percent;
      Iarray.map fst timed
