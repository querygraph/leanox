module
public import Std.Internal.UV.System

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
  let group ← osGetGroup (gid + (n.toUInt64 <<< 32))
  let other ← osGetGroup (123456789 + n.toUInt64)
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
