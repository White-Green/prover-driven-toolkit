import Init.System.IO

namespace PddCore.Archive
open System

/-- Win32 filesystem calls need extended absolute paths for deep Lake source
trees. Keep this spelling at the IO boundary, out of manifests and argv. -/
def ioPath (path : FilePath) (extended := false) : IO FilePath := do
  unless Platform.isWindows do return path
  let cwd ← IO.currentDir
  let absolute := (cwd / path).normalize.toString
  if absolute.startsWith "\\\\?\\" then return ⟨absolute⟩
  if !extended && absolute.utf8ByteSize < 240 then return path
  let parts := absolute.splitOn "\\"
  let rootParts := if absolute.startsWith "\\\\" then 4 else 1
  let mut components : Array String := #[]
  for part in parts do
    if part == ".." then
      if components.size > rootParts then components := components.pop
    else if part != "." then components := components.push part
  let normalized := String.intercalate "\\" components.toList
  if normalized.startsWith "\\\\" then
    return ⟨"\\\\?\\UNC\\" ++ (normalized.drop 2).toString⟩
  return ⟨"\\\\?\\" ++ normalized⟩

-- Lean 4.31's Windows readDir uses the CRT's opendir. For extended paths it
-- can enumerate the current directory instead. Use the toolchain's libuv for
-- that case. UV_FS is request type 6 in libuv's public ABI. Each invocation
-- allocates a private, aligned request buffer sized by the linked library.
@[extern c inline "({ extern size_t uv_req_size(int); size_t n = uv_req_size(6); lean_alloc_sarray(1, n, n); })"]
private opaque newFsRequest : BaseIO ByteArray

@[extern c inline "({ extern int uv_fs_scandir(void *, void *, const char *, int, void *); (uint32_t)uv_fs_scandir(NULL, lean_sarray_cptr(#1), lean_string_cstr(#2), 0, NULL); })"]
private opaque scan (request : @& ByteArray) (path : @& String) : BaseIO Int32

@[extern c inline "({
  extern int uv_fs_scandir_next(void *, void *);
  extern const char *uv_strerror(int);
  struct { const char *name; int type; } entry;
  int rc = uv_fs_scandir_next(lean_sarray_cptr(#1), &entry);
  rc < 0 ? lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(uv_strerror(rc))))
         : lean_io_result_mk_ok(lean_mk_string(entry.name));
})"]
private opaque nextName (request : @& ByteArray) : IO String

@[extern c inline "({ extern void uv_fs_req_cleanup(void *); uv_fs_req_cleanup(lean_sarray_cptr(#1)); lean_box(0); })"]
private opaque closeRequest (request : @& ByteArray) : BaseIO Unit

@[extern c inline "({
  extern int uv_fs_realpath(void *, void *, const char *, void *);
  extern void *uv_fs_get_ptr(const void *);
  extern const char *uv_strerror(int);
  void *req = lean_sarray_cptr(#1);
  int rc = uv_fs_realpath(NULL, req, lean_string_cstr(#2), NULL);
  rc < 0 ? lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(uv_strerror(rc))))
         : lean_io_result_mk_ok(lean_mk_string((const char *)uv_fs_get_ptr(req)));
})"]
private opaque resolveFinalPath (request : @& ByteArray) (path : @& String) : IO String

/-- A redirection check must resolve the final target. On Windows the toolchain's
realPath can return the input unchanged when the resolved target exceeds its buffer. -/
def archiveRealPath (path : FilePath) : IO FilePath := do
  unless Platform.isWindows do return ← IO.FS.realPath path
  let req ← newFsRequest
  try return ⟨← resolveFinalPath req (← ioPath path true).toString⟩
  finally closeRequest req

def readEntries (dir : FilePath) : IO (Array IO.FS.DirEntry) := do
  let path ← ioPath dir
  unless Platform.isWindows && path.toString.startsWith "\\\\?\\" do return ← path.readDir
  let req ← newFsRequest
  let count ← scan req path.toString
  try
    if count < 0 then throw (IO.userError s!"could not enumerate {dir} (libuv {count})")
    let mut entries := #[]
    for _ in [:count.toInt.toNat] do
      entries := entries.push ⟨dir, ← nextName req⟩
    return entries
  finally closeRequest req

end PddCore.Archive
