import Lake
open Lake DSL

package pdd_http where

require pdd_core from "../pdd-core"
require L4YAML from git "https://github.com/nasa-jpl/L4YAML.git"
  @ "1f1718c1cf62f5c0c126ff7c860b02d5f3b49852"
require «lean4-base64» from git
  "https://github.com/predictable-machines/lean4-base64" @
    "15d78695c5c1e2d6d2d911f5115321648edd3153"

@[default_target]
lean_lib PddHttpProfile where

lean_exe PddHttpProfileOpenApiTest where
  root := `PddHttpProfile.OpenApiTest

@[test_driver]
script tests do
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["exe", "PddHttpProfileOpenApiTest"]
  }
  child.wait
