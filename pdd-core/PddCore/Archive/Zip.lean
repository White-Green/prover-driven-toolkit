import PddCore.Archive.Common
import Zip.Archive

namespace PddCore.Archive.Zip
open System

/-- Decode from a single snapshot. Member names are validated before decompression. -/
def decode (data : ByteArray) : IO (Array (String × ByteArray)) := do
  let members ← _root_.Archive.entries data
  for entry in members do discard <| portablePath entry.path
  members.mapM fun entry => do
    return (entry.path, ← _root_.Archive.contents data entry entry.uncompressedSize)

def read (file : FilePath) : IO (Array (String × ByteArray)) := do
  decode (← IO.FS.readBinFile (← ioPath file))

def write (file : FilePath) (entries : Array (String × ByteArray)) : IO Unit := do
  for (name, _) in entries do discard <| portablePath name
  _root_.Archive.write (← ioPath file) entries

end PddCore.Archive.Zip
