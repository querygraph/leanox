(* Lean.Meta.mkNatLookupTable. The last entry also covers out-of-range
   indices. A balanced tree takes logarithmically many comparisons. *)
open Type_checker

let build c u ty index rows leaf =
  let app = Recursor.app c in
  let rec go lo hi =
    if hi=lo+1 then leaf rows.(lo) else
    let mid = lo + (hi-lo)/2 in
    let test = app "Nat.ble" [] [index;nat c (Z.of_int (mid-1))] in
    app "cond" [u] [ty;test;go lo mid;go mid hi] in
  if Array.length rows=0 then fail "empty natural number table";
  go 0 (Array.length rows)
