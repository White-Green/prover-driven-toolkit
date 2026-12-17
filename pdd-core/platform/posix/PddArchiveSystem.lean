import Init.System.IO

namespace PddArchiveSystem
open System

-- IO.FS.Handle.flush flushes userspace buffers. Receipt publication additionally
-- needs fsync on both the file and its directory. These FFI bindings each invoke
-- one libc function and return its native status code.
@[extern c inline "({ extern int open(const char *, int, ...); (uint32_t)open(lean_string_cstr(#1), 0); })"]
private opaque openReadOnly (path : @& String) : BaseIO Int32
@[extern "fsync"]
private opaque syncFd (fd : Int32) : BaseIO Int32
@[extern "close"]
private opaque closeFd (fd : Int32) : BaseIO Int32

def sync (path : FilePath) (_directory : Bool) : IO Unit := do
  let fd ← openReadOnly path.toString
  if fd < 0 then throw (IO.userError s!"could not open {path} for fsync")
  try
    if (← syncFd fd) != 0 then throw (IO.userError s!"fsync failed for {path}")
  finally discard <| closeFd fd

def publish (source destination : FilePath) : IO Unit :=
  IO.FS.hardLink source destination

end PddArchiveSystem
