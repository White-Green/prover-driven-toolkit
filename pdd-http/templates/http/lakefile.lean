import Lake
open Lake DSL

package http_app where

require pdd_http from "../pdd/pdd-http"

lean_lib App where

lean_exe PddProjectTool where
  root := `App.Tooling.Main
  supportInterpreter := true

@[default_target]
lean_exe AppHttp where
  root := `App.Generated.HttpMain

def invokeTool (args : List String) : ScriptM UInt32 := do
  let process ← IO.Process.spawn { cmd := "lake", args := #["exe", "PddProjectTool"] ++ args.toArray }
  process.wait

script pdd.generate args do invokeTool ("generate" :: args)

script pdd.check args do
  let fresh ← invokeTool ["generate", "--check"]
  if fresh != 0 then return fresh
  invokeTool ("check" :: args)

@[test_driver]
script tests do
  let build ← IO.Process.spawn { cmd := "lake", args := #["build", "AppHttp"] }
  let code ← build.wait
  if code != 0 then return code
  let lean := (← getWorkspace).lakeEnv.lean.lean
  let test ← IO.Process.spawn { cmd := lean.toString, args := #["--run", "tests/Http.lean"] }
  test.wait
