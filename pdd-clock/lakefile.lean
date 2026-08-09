import Lake
open Lake DSL

package pdd_clock where

require pdd_core from "../pdd-core"

@[default_target]
lean_lib PddClock where

lean_exe PddClockRuntimeTest where
  root := `PddClock.RuntimeTest

@[test_driver]
script tests do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddClockRuntimeTest"]
  }
  child.wait
