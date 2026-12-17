import Init.System.IO

namespace PddArchiveSystem
open System

/-- NUL-terminated UTF-16LE for the native wide-path APIs. -/
private def widePath (path : FilePath) : ByteArray := Id.run do
  let unit := fun (out : ByteArray) (n : Nat) => (out.push n.toUInt8).push (n / 256).toUInt8
  let mut out := ByteArray.empty
  for c in path.normalize.toString.toList do
    let n := c.toNat
    if n < 0x10000 then out := unit out n
    else
      let v := n - 0x10000
      out := unit (unit out (0xD800 + v / 1024)) (0xDC00 + v % 1024)
  return unit out 0

-- The CRT's _commit flushes the open file to disk. MoveFileExW with
-- MOVEFILE_WRITE_THROUGH (8) publishes the event durably and fails if it exists.
@[extern c inline "({ extern int _wopen(const uint16_t *, int, ...); (uint32_t)_wopen((const uint16_t *)lean_sarray_cptr(#1), 0x82); })"]
private opaque openReadWrite (path : @& ByteArray) : BaseIO Int32
@[extern "_commit"]
private opaque commitFd (fd : Int32) : BaseIO Int32
@[extern "_close"]
private opaque closeFd (fd : Int32) : BaseIO Int32
@[extern c inline "({ extern __declspec(dllimport) int __stdcall MoveFileExW(const uint16_t *, const uint16_t *, uint32_t); MoveFileExW((const uint16_t *)lean_sarray_cptr(#1), (const uint16_t *)lean_sarray_cptr(#2), 8) != 0; })"]
private opaque moveWriteThrough (source destination : @& ByteArray) : BaseIO Bool

def sync (path : FilePath) (directory : Bool) : IO Unit := do
  if directory then return
  let fd ← openReadWrite (widePath path)
  if fd < 0 then throw (IO.userError s!"could not open {path} for a durable write")
  try
    if (← commitFd fd) != 0 then throw (IO.userError s!"could not commit {path} to disk")
  finally discard <| closeFd fd

def publish (source destination : FilePath) : IO Unit := do
  unless ← moveWriteThrough (widePath source) (widePath destination) do
    throw (IO.userError s!"could not publish {source} at {destination} with write-through")

end PddArchiveSystem
