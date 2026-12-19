import PddPersist.Config
import PddPersist.Evolution
import PddPersist.Refinement

namespace PddPersist

/-- Optional interface-specific declaration, retaining the exact Lean value
    without making the storage layer depend on any server package. -/
structure PublishedService where
  interface : Type 1
  value : interface

def publishService {α : Type 1} (value : α) : PublishedService := ⟨α, value⟩

/-- One loaded archive. These are declarations, not names looked up at run
    time. The core generator has already composed the state history to S. -/
structure ArchivedRelease (S : Type) where
  pin : ReleasePin
  epoch : Deployment.Epoch
  driver : Deployment.Release
  Old : Type
  observe : Representation Old epoch.Storage
  migrate : Old → S → Prop
  service : Option PublishedService

structure ShippedRelease (S : Type) where
  driver : Deployment.Release
  Storage : Type
  observe : Representation S Storage
  service : Option PublishedService

/-- Each interface fixes its own kind of evidence. A proof candidate supplies
    the model, never the statement that will be checked on that model. -/
structure DeploymentProfile (S : Type) where
  Scenario : Type 1
  check : ArchivedRelease S → ShippedRelease S → Scenario → Prop

/-- Standalone applications can choose the joint execution condition in
    their reviewed plan. The HTTP loader uses the rolling profile instead. -/
def standaloneProfile (S : Type) : DeploymentProfile S where
  Scenario := ULift.{1} Prop
  check _ _ scenario := scenario.down

/-- The caller can vary the provider interpretation, but not the archived
    code, old observation, storage type, or state migration relation. -/
structure LoadedReleases (S : Type) (Provider : Type u) where
  current : ShippedRelease S
  archives : Provider → List (ArchivedRelease S)
  profile : DeploymentProfile S

end PddPersist
