import Lean.Data.Json
import PddCore.Archive.Sha256
import PddCore.Basic
import PddCore.Archive.Path

open Lean System

namespace PddCore.Archive

def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def digest (data : ByteArray) : String :=
  (Sha256.sha256 data).data.foldl (fun text byte =>
    (text.push (byte.toNat / 16).digitChar).push (byte.toNat % 16).digitChar) ""

def fileDigest (path : FilePath) : IO String := do
  return digest (← IO.FS.readBinFile (← ioPath path))

def checkSha (s : String) : IO Unit :=
  ensure (s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))) "Invalid SHA-256"

def field (j : Json) (key : String) : IO Json := IO.ofExcept (j.getObjVal? key)
def asString (j : Json) : IO String := IO.ofExcept j.getStr?
def asArray (j : Json) : IO (Array Json) := IO.ofExcept j.getArr?
def fields (j : Json) : IO (List (String × Json)) := do return (← IO.ofExcept j.getObj?).toList

private def quoted (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | '\x08' => out ++ "\\b"
      | '\x0c' => out ++ "\\f"
      | _ => if c.toNat < 32 then
          ((out ++ "\\u00").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
        else out.push c
  return out.push '"'

/-- The manifest's byte format is part of its SHA-256 identity. Object keys
are sorted and each member occupies its own two-space-indented line. -/
private partial def manifestJson (j : Json) (indent : String) : String := Id.run do
  let nested := indent ++ "  "
  let group := fun (left right : String) (items : List String) =>
    if items.isEmpty then left ++ right else
      left ++ "\n" ++ nested ++ String.intercalate (",\n" ++ nested) items ++ "\n" ++ indent ++ right
  match j with
  | .obj obj => return group "{" "}" (obj.toList.map fun (key, value) =>
      quoted key ++ ": " ++ manifestJson value nested)
  | .arr xs => return group "[" "]" (xs.toList.map (manifestJson · nested))
  | .str s => return quoted s
  | _ => return j.compress

def jsonBytes (j : Json) : ByteArray := (manifestJson j "" ++ "\n").toUTF8

open Std.Internal.Parsec Std.Internal.Parsec.String in
private partial def uniqueJson : Parser Json := do
  ws
  match ← peek! with
  | '{' =>
    skip
    ws
    let mut obj : Std.TreeMap.Raw String Json := ∅
    if (← peek!) == '}' then skip; return .obj obj
    repeat
      skipString "\""
      let key ← Json.Parser.str
      if obj.contains key then fail s!"duplicate JSON field {key}"
      ws
      skipString ":"
      obj := obj.insert key (← uniqueJson)
      ws
      match ← any with
      | '}' => return .obj obj
      | ',' => ws
      | _ => fail "expected ',' or '}'"
    fail "unterminated object"
  | '[' =>
    skip
    ws
    let mut items := #[]
    if (← peek!) == ']' then skip; return .arr items
    repeat
      items := items.push (← uniqueJson)
      ws
      match ← any with
      | ']' => return .arr items
      | ',' => pure ()
      | _ => fail "expected ',' or ']'"
    fail "unterminated array"
  | _ => Json.Parser.anyCore

def readJson (data : ByteArray) : IO Json := do
  let some text := String.fromUTF8? data | throw (IO.userError "expected UTF-8 JSON")
  IO.ofExcept <| (uniqueJson <* Std.Internal.Parsec.String.ws <* Std.Internal.Parsec.eof).run text

def loadJson (path : FilePath) : IO Json := do readJson (← IO.FS.readBinFile (← ioPath path))

def portablePath (name : String) : IO String := do
  ensure (!(name.contains '\\' || name.contains ':' || name.contains '\x00') &&
    (name.splitOn "/").all (fun part => !part.isEmpty && part != "." && part != ".."))
    s!"expected a portable relative file name: {name}"
  return name

def leanName (name : String) : IO String := do
  ensure ((name.splitOn ".").all fun part => match part.toList with
    | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest
    | [] => false) s!"expected a dotted Lean identifier: {name}"
  return name

private def windowsPathKey (entry : String) : String :=
  let path := (FilePath.mk entry).normalize.toString.toLower
  (String.intercalate "\\" ((path.splitOn "\\").filter (· != "."))).dropEndWhile (· == '\\') |>.toString

/-- Lake's buildO defaults to bare cc. MSYS's usr/bin/cc targets the POSIX
runtime rather than Lean's Windows ABI. Only adjust an actual MSYS selection
and look in the same installation for a compiler targeting this architecture. -/
private def preferNativeCC (entries : Array String) : IO (Array String) := do
  let some i ← entries.findIdxM? (fun entry => (FilePath.mk entry / "cc.exe").pathExists)
    | return entries
  let selected := FilePath.mk ((FilePath.mk entries[i]!).normalize.toString.dropEndWhile (· == '\\')).toString
  unless selected.fileName.map String.toLower == some "bin" &&
      ((selected.parent.bind (·.fileName)).map String.toLower) == some "usr" &&
      (← (selected / "msys-2.0.dll").pathExists) do return entries
  let systems := if Platform.target.startsWith "x86_64" then ["mingw64", "ucrt64", "clang64"]
    else if Platform.target.startsWith "aarch64" then ["clangarm64"] else []
  let some install := selected.parent.bind (·.parent) | return entries
  for system in systems do
    let bin := install / system / "bin"
    if ← (bin / "cc.exe").pathExists then
      return entries.extract 0 i ++ #[bin.toString] ++ entries.extract i entries.size
  return entries

/-- PATH for archive subprocesses, with an optional selected Lake bin directory
first. Preserve the first spelling of duplicate Windows entries across nested calls. -/
def archiveChildPath (toolDir : Option FilePath := none) : IO String := do
  let inherited := (← IO.getEnv "PATH").getD ""
  let path := toolDir.elim inherited fun dir =>
    dir.toString ++ String.singleton System.SearchPath.separator ++ inherited
  unless Platform.isWindows do return path
  let entries := (path.splitOn ";").filter (!·.isEmpty)
  let mut paths := #[]
  let mut seen : Std.HashSet String := {}
  for entry in ← preferNativeCC entries.toArray do
    let key := windowsPathKey entry
    unless seen.contains key do
      seen := seen.insert key
      paths := paths.push entry
  return String.intercalate ";" paths.toList

/-- Nested Lake calls compute their own Lean search paths. -/
def archiveChildEnv : IO (Array (String × Option String)) := do
  let base := PddCore.lakeChildEnv
  unless Platform.isWindows do return base
  -- Win32 looks up environment keys case-insensitively. Lean's process
  -- overrides match the inherited key spelling; remove the conventional
  -- mixed-case spelling before installing the de-duplicated value.
  return (base.push ("Path", none)).push ("PATH", some (← archiveChildPath))

def run (cmd : String) (args : Array String) (cwd : Option FilePath := none) : IO String := do
  let env ← archiveChildEnv
  let out ← IO.Process.output { cmd, args, cwd, env }
  ensure (out.exitCode == 0) s!"{cmd} {String.intercalate " " args.toList} failed ({out.exitCode}):\n{out.stdout}{out.stderr}"
  return out.stdout

end PddCore.Archive
