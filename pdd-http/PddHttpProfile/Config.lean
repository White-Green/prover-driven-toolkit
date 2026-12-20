import PddCore.Config
import PddHttpProfile.IncludeSyntax

namespace PddHttp

structure Config where
  openapi_spec : String := "api/openapi.yaml"
  /-- Specify the actual surface type, e.g. `some storage.state`, to require
      state transitions for every operation, even with an empty generator list. -/
  state : Option Type := none
  /-- The reviewed predicate is fixed before the handler and its model are
      written. Only the stateless (Unit) case has a default. -/
  invariant : state.getD Unit → Prop := by exact fun (_ : Unit) => True
  /-- Observations made public by a transaction at its linearization point. -/
  event : Type := Empty

/-- A checked entrypoint for the directory layout. Keep the command grammar
    separate from the implementation so source checks never load application code. -/
def project (cfg : PddCore.Config) (name : String) : PddCore.Project :=
  let policy := cfg.policy ["PddCore.Config", "PddHttpProfile.Config",
    "PddHttpProfile.Include", "PddHttpProfile.Recommended", "PddHttpProfile.Shared", "Std.Http",
    "PddPersist.Config", "PddPersist.Migrate", "PddPersist.Archives", "PddPersist.Rolling",
    "PddToolkit.Deployment",
    "PddPersistSQLite.Driver", "PddPersistFilesystem.Driver"]
    [`PddHttpProfile.IncludeSyntax]
  let policy := { policy with externalImports := policy.externalImports.map fun entry =>
    if entry.role == .reviewedComposition then
      { entry with allowedPrefixes := entry.allowedPrefixes ++ ["PddToolkit.Http",
        "PddPersist.Setup", "PddPersistSQLite.Setup"] }
    else entry }
  let base := cfg.project name policy "Http"
    [`main, `PddHttp.Generated.accepted, `PddHttp.Generated.sharedAccepted]
  { base with checkPrepared := do
      let lock ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile "release.lock")
      let service := do
        let refs ← lock.getObjVal? "currentRefs"
        let entry ← refs.getObjVal? "service"
        entry.getObjValAs? String "name"
      unless service.isOk do
        throw <| IO.userError "Prepared HTTP releases must register rollover.service and a storage contract" }

end PddHttp
