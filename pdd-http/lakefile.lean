import Lake
open Lake DSL

package pdd_http where

require pdd_core from "../pdd-core"
require L4YAML from git "https://github.com/nasa-jpl/L4YAML.git"
  @ "e294c713bb52e203c2661f38fd01e3211ab8f245"
require «lean4-base64» from git
  "https://github.com/predictable-machines/lean4-base64" @
    "15d78695c5c1e2d6d2d911f5115321648edd3153"

@[default_target]
lean_lib PddHttpProfile where

lean_exe PddHttpProfileOpenApiTest where
  root := `PddHttpProfile.OpenApiTest

private def scaffoldCommand (args : List String) : ScriptM IO.Process.SpawnArgs := do
  let ws ← getWorkspace
  let some pkg := ws.findPackageByName? `pdd_http | error "missing pdd_http package"
  let src := pkg.dir / "PddHttpProfile" / "Scaffold.lean"
  return { cmd := ws.lakeEnv.lean.lean.toString
           args := #["--run", src.toString, pkg.dir.toString] ++ args.toArray }

/-- Copy the ordinary Lake project under templates/http to a new or empty directory. -/
script init args do
  let child ← IO.Process.spawn (← scaffoldCommand args)
  child.wait

@[test_driver]
script tests do
  IO.FS.withTempDir fun dir => do
    let app := dir / "example app"
    IO.FS.createDir app
    let command ← scaffoldCommand [app.toString]
    let created ← IO.Process.output command
    unless created.exitCode == 0 do error created.stderr
    for path in ["Config/PddConfig.lean", "Spec/Spec.lean", "LLMGenerated/Impl.lean",
        "LLMGenerated/Proof.lean", "Entrypoint/Http.lean", "PddTool.lean", "api/openapi.yaml"] do
      unless ← (app / path).pathExists do error s!"init omitted {path}"
    let input := app / "api" / "openapi.yaml"
    IO.FS.writeFile input "local edits"
    let repeated ← IO.Process.output command
    unless repeated.exitCode != 0 && (← IO.FS.readFile input) == "local edits" do
      error "init did not protect an existing application"
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddHttpProfileOpenApiTest"]
  }
  let code ← child.wait
  if code != 0 then return code
  let modules ← IO.Process.spawn {
    cmd := "lake"
    args := #["build", "PddHttpProfile.Include", "PddHttpProfile.RecommendedTest", "PddHttpProfile.SharedTest"] }
  let code ← modules.wait
  if code != 0 then return code
  for name in ["Include", "Stateful", "Credentials", "CredentialsStatus", "Typed", "TypedCredentials"] do
    let child ← IO.Process.spawn {
      cmd := "lake"
      args := #["--offline", "env", "lean", "--trust=0", s!"tests/{name}.lean"] }
    let code ← child.wait
    if code != 0 then return code
  return 0
