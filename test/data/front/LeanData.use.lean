import Lean.Data

open Lean

def decodePosition (wire : String) : Except String Lsp.Position := do
  let .response id result ← (fromJson? (← Json.parse wire) : Except String JsonRpc.Message)
    | throw "expected response"
  unless id == 23 do throw "wrong request"
  fromJson? result

#eval show IO Unit from do
  let file := FileMap.ofString "abc\nλ😀x"
  let pos := file.utf8PosToLspPos ⟨10⟩
  let reply := JsonRpc.Message.response 23 (toJson pos)
  let .ok decoded := decodePosition (toJson reply).compress
    | throw (IO.userError "JSON-RPC round trip")
  unless decoded == ⟨1, 3⟩ && (file.lspPosToUtf8Pos decoded).byteIdx == 10 do
    throw (IO.userError "UTF-16 column or UTF-8 offset")
  let names := NameTrie.empty.insert `Doc 0
  let indexed := names.insert `Doc.line decoded.character
  let key := `Doc.line.endPos
  unless names.findLongestPrefix? key == some 0 && indexed.findLongestPrefix? key == some 3 do
    throw (IO.userError "persistent prefix lookup")
  IO.println s!"{decoded.line} {decoded.character} {indexed.findLongestPrefix? key}"
