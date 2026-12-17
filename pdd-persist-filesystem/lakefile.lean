import Lake
open Lake DSL

package pdd_persist_filesystem where

require pdd_persist from "../pdd-persist"

@[default_target]
lean_lib PddPersistFilesystem where

@[test_driver]
lean_lib PddPersistFilesystemTests where
  roots := #[`PddPersistFilesystem.DeploymentTest]
