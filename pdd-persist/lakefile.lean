import Lake
open Lake DSL

package pdd_persist where

require pdd_core from "../pdd-core"
require pdd_evolution from "../pdd-evolution"

@[default_target]
lean_lib PddPersist where

lean_exe PddPersistRefinementTest where
  root := `PddPersist.RefinementTest

@[test_driver]
script tests do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddPersistRefinementTest"]
  }
  child.wait
