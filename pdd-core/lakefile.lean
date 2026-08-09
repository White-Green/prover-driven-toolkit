import Lake
open Lake DSL

package pdd_core where

@[default_target]
lean_lib PddCore where

lean_exe PddCoreSourcePolicyTest where
  root := `PddCore.SourcePolicyTest

def runProcess (cmd : String) (args : Array String) : ScriptM UInt32 := do
  let child <- IO.Process.spawn { cmd := cmd, args := args }
  child.wait

@[test_driver]
script tests do
  runProcess "lake" #["exe", "PddCoreSourcePolicyTest"]
