(* A jump assigns its arguments simultaneously to consecutive frame
   slots. Plan it once, so the interpreter needs no temporary array. *)
type move = Copy of int * Ir.arg | Swap of int * int
type t = move list

let plan ~base args =
  let n = Array.length args in
  let readers = Array.make n 0 in
  let source i = match args.(i) with
    | Ir.Var x when x >= base && x - base < n -> Some (x-base)
    | _ -> None in
  for i = 0 to n-1 do
    Option.iter (fun j -> readers.(j) <- readers.(j)+1) (source i)
  done;
  let moves = ref [] in
  (* A destination is safe to overwrite once the last reader of its
     old value has run. Each copy releases at most one more slot. *)
  let rec drain i =
    if readers.(i) = 0 then begin
      readers.(i) <- -1;
      moves := Copy (base+i,args.(i)) :: !moves;
      match source i with
      | None -> ()
      | Some j -> readers.(j) <- readers.(j)-1; drain j
    end in
  for i = 0 to n-1 do drain i done;
  (* The remaining slots each read and are read exactly once. Rotate
     each cycle by swapping neighbors. A self-copy takes no moves. *)
  let rec rotate start i =
    readers.(i) <- -1;
    match source i with
    | Some j when j = start -> ()
    | Some j -> moves := Swap (base+i,base+j) :: !moves; rotate start j
    | None -> assert false in
  for i = 0 to n-1 do
    if readers.(i) > 0 then rotate i i
  done;
  List.rev !moves

let rec apply (vars : Ir_value.value array) = function
  | [] -> ()
  | Copy (dst,src)::rest ->
      vars.(dst) <- Ir_frame.read vars src;
      apply vars rest
  | Swap (i,j)::rest ->
      let old = vars.(i) in
      vars.(i) <- vars.(j);
      vars.(j) <- old;
      apply vars rest
