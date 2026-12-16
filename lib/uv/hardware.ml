(* Objects precede scalars in Lean's CPUInfo. Each CPUTimes record
   consists of five UInt64 fields in libuv order. *)
open Ir_value

external cpu_info : unit -> (string * int * bytes) array = "leanox_cpu_info"
external free : unit -> int64 = "leanox_free_memory"
external total : unit -> int64 = "leanox_total_memory"
external constrained : unit -> int64 = "leanox_constrained_memory"
external available : unit -> int64 = "leanox_available_memory"

let cpu (model,speed,times) =
  let scalar = Bytes.create 8 in
  Bytes.set_int64_le scalar 0 (Int64.of_int speed);
  with_scalars 0 [|of_string model; with_scalars 0 [||] times|] scalar

external interfaces : unit ->
  (string * string * bool * Unix.inet_addr * Unix.inet_addr) array = "leanox_interfaces"

let interface (name,mac,loopback,address,mask) =
  let octets = Array.init (String.length mac) (fun i -> of_int (Char.code mac.[i])) in
  let fields = [|of_string name; of_array octets; Ir_async.of_ip address; Ir_async.of_ip mask|] in
  with_scalars 0 fields (Bytes.make 1 (if loopback then '\001' else '\000'))

let memory read = Some (fun () -> of_uint64 (read ()))

let find = function
  | "Std.Net.interfaceAddresses" -> Some (fun () -> of_array (Array.map interface (interfaces ())))
  | "Std.Internal.UV.System.cpuInfo" -> Some (fun () -> of_array (Array.map cpu (cpu_info ())))
  | "Std.Internal.UV.System.freeMemory" -> memory free
  | "Std.Internal.UV.System.totalMemory" -> memory total
  | "Std.Internal.UV.System.constrainedMemory" -> memory constrained
  | "Std.Internal.UV.System.availableMemory" -> memory available
  | _ -> None
