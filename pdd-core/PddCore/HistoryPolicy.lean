import Lean.Data.Json

namespace PddCore.SemanticHistory

open Lean

structure Entry where
  module : String
  name : String
deriving BEq, FromJson, ToJson

/-- Capture-time provenance of an expanded proposition. Its source library is
    deliberately unnecessary when replaying the resulting application module. -/
structure ClaimSource extends Entry where
  sourceModule : String
  source : String
deriving FromJson, ToJson

/-- The names are exact kernel declarations, not prefixes. An opaque operation
    can be a whole provider value whose methods are transparent projections. -/
structure Contract where
  module : String
  operations : List String
  laws : List String
  symbols : List String := []
deriving ToJson

private def optionalList (j : Json) (key : String) (α : Type) [FromJson α] :
    Except String (List α) := do
  let obj ← j.getObj?
  match obj.get? key with
  | none => return []
  | some value => fromJson? value

instance : FromJson Contract where
  fromJson? j := return {
    module := ← j.getObjValAs? String "module"
    operations := ← j.getObjValAs? (List String) "operations"
    laws := ← j.getObjValAs? (List String) "laws"
    symbols := ← optionalList j "symbols" String }

structure Policy where
  modules : List String
  roots : List Entry
  contracts : List Contract := []
  foundationModules : List String := []
  /-- The caller must verify these sources against the supplied, pinned parent
      history directories before admitting them here. -/
  historicalModules : List String := []
  statements : List Entry := []
  statementSources : List ClaimSource := []
deriving ToJson

instance : FromJson Policy where
  fromJson? j := return {
    modules := ← j.getObjValAs? (List String) "modules"
    roots := ← j.getObjValAs? (List Entry) "roots"
    contracts := ← optionalList j "contracts" Contract
    foundationModules := ← optionalList j "foundationModules" String
    historicalModules := ← optionalList j "historicalModules" String
    statements := ← optionalList j "statements" Entry
    statementSources := ← optionalList j "statementSources" ClaimSource }

end PddCore.SemanticHistory
