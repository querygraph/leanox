open Leanox

let mask () = Unix.sigprocmask Unix.SIG_BLOCK []

let () = if Sys.unix then begin
  let poll = Ir_poll.create () in
  let wait f = Ir_poll.wait poll f in
  let initial = Unix.sigprocmask Unix.SIG_UNBLOCK [Sys.sigprof] in
  Fun.protect ~finally:(fun () -> ignore (Unix.sigprocmask Unix.SIG_SETMASK initial)) (fun () ->
    let before = mask () in
    assert (wait mask = before);
    ignore (Ir_poll.select poll [] [] 0.);
    assert (Z.equal (Ir_poll.idle_ns poll) Z.zero);
    assert (Ir_poll.enable poll ~measure:false ~block_sigprof:true);
    assert (List.mem Sys.sigprof (wait mask));
    assert (mask () = before);
    assert (Ir_poll.enable poll ~measure:true ~block_sigprof:false);
    assert (not (Ir_poll.enable poll ~measure:false ~block_sigprof:false));
    ignore (Ir_poll.select poll [] [] 0.001);
    let elapsed = Ir_poll.idle_ns poll in
    assert (Z.sign elapsed > 0 && mask () = before);
    let interrupted () =
      assert (List.mem Sys.sigprof (mask ()));
      Unix.sleepf 0.001;
      raise Exit in
    (match wait interrupted with
     | exception Exit -> ()
     | _ -> failwith "lost poll exception");
    assert (mask () = before);
    assert (Z.gt (Ir_poll.idle_ns poll) elapsed))
end
