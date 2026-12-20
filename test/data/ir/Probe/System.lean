module
public import Std.Internal.UV.System
public import Std.Time.Zoned.Database.Windows

open Std.Internal.UV.System

-- Compare the two process-local APIs inside each runner. Only return
-- stable observations, so the two processes may have different PIDs,
-- executable paths, clocks and working directories.
public def systemQueries (n : Nat) : IO String := do
  let start ← hrtime
  let pid := (← osGetPid).toNat == (← IO.Process.getPID).toNat
  let parent := (← osGetPpid) != 0
  let path := (← exePath) == (← IO.appPath).toString
  let dir := (← cwd) == (← IO.currentDir).toString
  let failed ← try chdir ""; pure false catch _ => pure true
  let user ← osGetPasswd
  let gid := user.gid.getD 0
  let group ← try osGetGroup (gid.toNat + (n <<< 32)) catch e => pure (some ⟨toString e, 0, #[]⟩)
  let other ← osGetGroup (123456789 + n)
  let key := if n == 0 then "LEANOX_TEST_VALUE" else "LEANOX_MISSING_VALUE"
  let value ← osGetenv key
  let pairs := (← osEnviron).filter (fun p : String × String => p.1 == key)
  let names := hash (user.username, user.uid, user.gid, user.shell, user.homedir,
    group.map fun g => (g.groupname, g.gid, g.members), other.map GroupInfo.gid)
  let os ← osUname
  let host := hash (← osGetHostname, os.sysname, os.release, os.version, os.machine)
  let home := hash (← osHomedir)
  let tmp := hash (← osTmpdir)
  let clock := (← hrtime) >= start
  return s!"{pid} {parent} {path} {dir} {failed} {decide clock} {names} {host} {home} {tmp} {value} {pairs}"

private def counters (r : RUsage) : Array UInt64 :=
  #[r.userTime, r.systemTime, r.maxRSS, r.ixRSS, r.idRSS, r.isRSS, r.minFlt,
    r.majFlt, r.nSwap, r.inBlock, r.outBlock, r.msgSent, r.msgRecv, r.signals,
    r.voluntaryCS, r.involuntaryCS]

private def outcome (action : IO Unit) : IO String := do
  try
    action
    return "ok"
  catch e => return toString e

-- Only set the current process to its existing priority. Use an impossible
-- PID to compare argument validation with failure in the system call.
public def resourceQueries (n : Nat) : IO String := do
  let before ← getrusage
  let start ← uptime
  let p ← osGetPriority 0
  let self ← osGetPriority (← osGetPid)
  -- Lean 4.37 rejects an id beyond pid_t instead of narrowing it.
  let narrowed ← outcome (discard (osGetPriority (n.toUInt64 <<< 32)))
  let same ← outcome (osSetPriority 0 p)
  let missing := (2147483647 : UInt64)
  let read ← outcome (discard (osGetPriority missing))
  let mut writes := #[]
  for level in #[-21, -20, 19, 20, 4294967296, -4294967296] do
    writes := writes.push (← outcome (osSetPriority missing level))
  let elapsed := (← uptime) >= start
  let after ← getrusage
  -- User and system time leave out: on macOS a process's times can step
  -- back slightly when its threads exit, as domains do at -j 8.
  let monotone := (((counters before).zip (counters after)).extract 2).all fun (a,b) => a <= b
  return s!"{p == self} {narrowed} {same} {read} {writes} {decide elapsed} {after.maxRSS != 0} {monotone}"

open Std.Time.Database.Windows

public def windowsQueries (n : Nat) : IO String := do
  let time := n.toInt64
  let transition ← outcome (discard (getNextTransition "UTC" time (n == 0)))
  let zone ← outcome (discard (getLocalTimeZoneIdentifierAt time))
  return s!"{transition} {zone}"

-- The test driver runs this batch in its own process. Each parallel
-- caller owns one key, also visible to children spawned after a write.
public def environmentChanges (n : Nat) : IO String := do
  let key := s!"LEANOX_MUTABLE_{n}"
  osUnsetenv key
  let missing ← osGetenv key
  osSetenv key "old"
  osSetenv key s!"λ={n}"
  let read ← IO.getEnv key
  let listed := (← osEnviron).filter (·.1 == key)
  let child ← IO.Process.output { cmd := "/bin/sh", args := #["-c", "printf %s \"$" ++ key ++ "\""] }
  osSetenv key ""
  let empty ← osGetenv key
  osUnsetenv key
  osUnsetenv key
  let removed ← IO.getEnv key
  let nul := String.singleton (Char.ofNat 0)
  let errors ← [osSetenv "" "v", osUnsetenv "", osSetenv "a=b" "v", osUnsetenv "a=b",
    osSetenv (key ++ nul) "v", osSetenv key ("v" ++ nul), osUnsetenv (key ++ nul)].mapM outcome
  return s!"{missing} {read} {listed} {child.exitCode} {child.stdout} {empty} {removed} {errors} {← osGetenv key}"
