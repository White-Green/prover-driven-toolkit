import Lake
open Lake DSL

package pdd_persist_sqlite where

require pdd_persist from "../pdd-persist"
require sqlite_formal from "../sqlite-formal"

@[default_target]
lean_lib PddPersistSQLite where

-- A package sharing the PddPersistSQLite namespace must also share its
-- compiled module directory. The application supplies its frozen sources.
-- Lake resolves overlapping roots in reverse declaration order. Keep this
-- after the general library so the versioned subtree takes precedence.
lean_lib ArchivedSQLiteContracts where
  srcDir := (get_config? sqliteHistory).getD "."
  roots := if (get_config? sqliteHistory).isSome then #[`PddPersistSQLite.History] else #[]
  globs := if (get_config? sqliteHistory).isSome then #[.submodules `PddPersistSQLite.History] else #[]

lean_exe PddPersistSQLiteCertificateTest where
  root := `PddPersistSQLite.CertificateTest

@[test_driver]
script tests do
  let build ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "PddPersistSQLiteCertificateTest"]
  }
  let buildResult ← build.wait
  if buildResult != 0 then return buildResult
  let positive ← IO.Process.spawn {
    cmd := "lake"
    args := #["env", "lean", "--trust=0", "PddPersistSQLite/CertificateTest.lean"]
  }
  let positiveResult ← positive.wait
  if positiveResult != 0 then return positiveResult
  let runtime ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddPersistSQLiteCertificateTest"]
  }
  let runtimeResult ← runtime.wait
  if runtimeResult != 0 then return runtimeResult
  for (file, requiredGoal) in [
      ("tests/reject-foreign-history-law.lean", "OtherVersion.provider")] do
    let rejected ← IO.Process.output {
      cmd := "lake"
      args := #["env", "lean", "--trust=0", file]
    }
    if rejected.exitCode == 0 then
      IO.eprintln s!"regression: invalid certificate accepted in {file}"
      return 1
    if ((rejected.stdout ++ rejected.stderr).splitOn requiredGoal).length < 2 then
      IO.eprintln s!"unexpected failure in {file}: {rejected.stdout}{rejected.stderr}"
      return 1
    IO.println s!"rejected invalid certificate: {file}"
  return 0
