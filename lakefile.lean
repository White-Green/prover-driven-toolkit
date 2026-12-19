import Lake

open Lake DSL

package pdd_toolkit where

require pdd_core from "pdd-core"
require pdd_evolution from "pdd-evolution"
require pdd_cli from "pdd-cli"
require pdd_http from "pdd-http"
require crypto_formal from "crypto-formal"
require pdd_crypto from "pdd-crypto"
require pdd_clock from "pdd-clock"
require pdd_persist from "pdd-persist"
require sqlite_formal from "sqlite-formal"
require pdd_persist_sqlite from "pdd-persist-sqlite" with
  (match get_config? sqliteHistory with
   | some dir => ({} : Lean.NameMap String).insert `sqliteHistory dir
   | none => {})
require pdd_persist_filesystem from "pdd-persist-filesystem"

@[default_target]
lean_lib PddToolkit where

@[test_driver]
script tests do
  let build ← IO.Process.spawn {
    cmd := "lake", args := #["--offline", "build", "PddToolkit.DeploymentTest", "PddToolkit.Http",
      "PddHttpProfile.Include"] }
  let code ← build.wait
  if code != 0 then return code
  -- Re-expand the YAML input on every run.
  let rolling ← IO.Process.spawn {
    cmd := "lake", args := #["--offline", "env", "lean", "--trust=0", "PddToolkit/RollingHttpTest.lean"] }
  let code ← rolling.wait
  if code != 0 then return code
  let test ← IO.Process.spawn {
    cmd := "lake", args := #["--offline", "env", "lean", "--trust=0", "--run", "PddToolkit/HttpTest.lean"] }
  test.wait
