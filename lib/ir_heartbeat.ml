(* Lean's heartbeats: the small objects a thread has allocated, which
   maxHeartbeats and synthInstance.maxHeartbeats bound. Elaboration can
   depend on them: Mathlib cuts doomed instance searches short by them
   and recovers. LeanOx counts what Lean's IR allocates (constructors
   that are not reuses, and partial applications) in the domain running
   the job; allocations inside runtime primitives are not counted, so
   the count runs slightly below Lean's and a limit trips a little later.

   As in Lean, a task starts at zero, a job keeps its count across
   suspensions, and forcing a thunk does not count toward the forcer. *)
let counter = (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref 0)
let[@inline] here () = (Domain.DLS.get [@alert "-unsafe_multidomain"]) counter
