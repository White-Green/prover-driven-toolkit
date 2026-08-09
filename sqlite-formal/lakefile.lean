import Lake
open Lake DSL

package sqlite_formal where

require leansqlite from git
  "https://github.com/leanprover/leansqlite" @
    "a1d21d8b5f230205bb04c3bff479383f66802c0b"

@[default_target]
lean_lib SQLiteFormal where

lean_exe SQLiteFormalSemanticsTest where
  root := `SQLiteFormal.SemanticsTest

@[test_driver]
script tests do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "SQLiteFormalSemanticsTest"]
  }
  child.wait
