import Lake
open Lake DSL

package pdd_evolution where

require pdd_core from "../pdd-core"

@[default_target]
lean_lib PddEvolution where

@[test_driver]
lean_lib PddEvolutionTests where
  roots := #[`PddEvolution.CoreTest, `PddEvolution.AdapterTest, `PddEvolution.RoutingTest,
             `PddEvolution.TranscriptTest, `PddEvolution.AtomicTest]
