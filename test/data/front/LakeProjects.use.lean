import Lake
import LakeMain

open Lake Toml

def libraryName (text : String) : IO (Option String) := do
  let input := Lean.Parser.mkInputContext text "lakefile.toml"
  match ← (loadToml input).toBaseIO with
  | .error _ => return none
  | .ok table =>
    let some (.array _ #[.table _ lib]) := table.find? `lean_lib | return none
    let some (.string _ name) := lib.find? `name | return none
    return some name

#eval show IO Unit from do
  let project := "name = 'policy'\n[[lean_lib]]\nname = 'Policies'\n"
  unless (← libraryName project) == some "Policies" do throw <| IO.userError "missing library"
  unless (← libraryName (project ++ "name = 'duplicate'\n")) == none do
    throw <| IO.userError "accepted duplicate key"

#check Lake.cli
#eval show IO Unit from do
  unless (← main ["--version"]) == 0 do throw <| IO.userError "Lake CLI failed"
