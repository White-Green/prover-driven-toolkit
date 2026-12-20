import PddPersist.Archives
import PddPersist.Evolution
import PddPersist.Refinement
import PddEvolution.Release

namespace PddPersist

inductive WriteOutcome where
  | success
  | notApplied
  | unknown

/-- The reviewed binding for one archived implementation and one provider.
    Both surface observations refer to the same durable image. The epoch's
    exit predicate determines the cuts at which it may hand off storage. -/
structure ArchivedStore (Surface : Type) where
  epoch : Deployment.Epoch
  Old : Type
  archived : Representation Old epoch.Storage
  current : Representation Surface epoch.Storage

namespace ArchivedStore

variable {Surface : Type} (s : ArchivedStore Surface)

def Image (store : s.epoch.Storage) : Prop :=
  ∃ c, Deployment.Reach s.epoch.model c ∧ s.epoch.exit c ∧ s.epoch.observe c.world = store

/-- Every eligible image has a meaning. The read and write conditions below
    quantify over all such meanings, including nondeterministic relations. -/
structure Covered : Prop where
  existsImage : ∃ store, s.Image store
  represents : ∀ store, s.Image store → ∃ old, s.archived old store

def Readable (invariant : Surface → Prop) (migrate : s.Old → Surface → Prop) : Prop :=
  ∀ store, s.Image store → ∀ old, s.archived old store →
    (∃ value, s.current value store) ∧
      ∀ value, s.current value store → migrate old value ∧ invariant value

/-- The reviewed plan selects the actual write program and the logical
    transitions it should implement. The request type ranges over supported
    commands, not arbitrary values of the new surface. A command may have a
    domain (e.g. an existing key) and a dependent reply type. -/
structure Writer where
  Action : Type → Type u
  model : PddCore.ExecutionModel Action
  sameStore : model.State = s.epoch.Storage
  program : PddCore.Program Action
  valid : s.Old → program.Request → Prop
  outcome : (request : program.Request) → program.Response request → WriteOutcome
  post : s.Old → (request : program.Request) → program.Response request → Surface → Prop

def Writer.runs {s : ArchivedStore Surface} (w : s.Writer) (request : w.program.Request)
    (before : s.epoch.Storage) (reply : w.program.Response request) (after : s.epoch.Storage) : Prop :=
  ∃ trace, w.model.runs (w.program.run request) (cast w.sameStore.symm before) reply
    (cast w.sameStore.symm after) trace

/-- Preserving modes remain in force after any finite sequence of writes.
    Interleavings with active peers are covered by the deployment model. -/
inductive AfterWrites (w : s.Writer) : s.epoch.Storage → Prop where
  | archived (image : s.Image store) : AfterWrites w store
  | next (prior : AfterWrites w before) (view : s.archived old before)
      (valid : w.valid old req)
      (run : w.runs req before reply after) : AfterWrites w after

def domain (w : s.Writer) : Option (s.Old → Surface → Prop) → StatePred s.epoch.Storage
  | none => s.Image
  | some _ => s.AfterWrites w

/-- New fields may be projected away. The approved legacy view of a written
    value need not be the inverse of the initial surface migration. -/
def committed (invariant : Surface → Prop) (w : s.Writer) (legacy : Option (s.Old → Surface → Prop))
    (old : s.Old) (req : w.program.Request) (reply : w.program.Response req)
    (after : s.epoch.Storage) : Prop :=
  (∃ value, s.current value after) ∧
  (∀ value, s.current value after → w.post old req reply value ∧ invariant value) ∧
  ∀ compatible ∈ legacy, (∃ prior, s.archived prior after) ∧
    ∀ prior, s.archived prior after → ∀ value, s.current value after → compatible prior value

/-- A failed write on a legacy image need not make it readable by the new
    program. Every uncertain outcome must be either unchanged or a valid
    commit. No retry rule is assumed for application commands. -/
def result (invariant : Surface → Prop) (w : s.Writer) (legacy : Option (s.Old → Surface → Prop))
    (before : s.epoch.Storage) (old : s.Old) (req : w.program.Request)
    (reply : w.program.Response req) (after : s.epoch.Storage) : Prop :=
  match w.outcome req reply with
  | .success => s.committed invariant w legacy old req reply after
  | .notApplied => after = before
  | .unknown => after = before ∨ s.committed invariant w legacy old req reply after

structure Writable (invariant : Surface → Prop) (w : s.Writer)
    (legacy : Option (s.Old → Surface → Prop)) : Prop where
  commands : ∀ before, s.domain w legacy before → ∀ old, s.archived old before → ∃ req, w.valid old req
  progress : ∀ before, s.domain w legacy before → ∀ old, s.archived old before →
    ∀ req, w.valid old req → ∃ reply after, w.runs req before reply after ∧ w.outcome req reply = .success
  sound : ∀ before, s.domain w legacy before → ∀ old, s.archived old before →
    ∀ req, w.valid old req → ∀ reply after, w.runs req before reply after →
      s.result invariant w legacy before old req reply after

end ArchivedStore

/-- The frozen mode determines the exact evidence required. A read-only
    archive needs no writer, and an unsupported pin is absent from the list. -/
inductive DataAccess (Surface : Type) : DataMode → Type (u + 1) where
  | read (s : ArchivedStore Surface) (migrate : s.Old → Surface → Prop) : DataAccess Surface .read
  | readWrite (s : ArchivedStore Surface) (migrate : s.Old → Surface → Prop) (w : s.Writer.{u}) :
      DataAccess Surface .readWrite
  | writePreserving (s : ArchivedStore Surface) (w : s.Writer.{u})
      (compatible : s.Old → Surface → Prop) : DataAccess Surface .writePreserving
  | readWritePreserving (s : ArchivedStore Surface) (migrate : s.Old → Surface → Prop)
      (w : s.Writer.{u}) (compatible : s.Old → Surface → Prop) : DataAccess Surface .readWritePreserving

def DataAccess.Required {Surface : Type} {mode : DataMode}
    (invariant : Surface → Prop) : DataAccess Surface mode → Prop
  | .read s migrate => s.Covered ∧ s.Readable invariant migrate
  | .readWrite s migrate w => s.Covered ∧ s.Readable invariant migrate ∧ s.Writable invariant w none
  | .writePreserving s w compatible => s.Covered ∧ s.Writable invariant w (some compatible)
  | .readWritePreserving s migrate w compatible =>
      s.Covered ∧ s.Readable invariant migrate ∧ s.Writable invariant w (some compatible)

def Deployment.Release.program (r : Deployment.Release) :
    PddCore.Program (PddCore.EffectProgram r.Op) := ⟨r.Input, r.Output, r.run⟩

/-- Equality is of declarations including their dependent types. In
    particular a witness cannot substitute another store or another driver
    with the same request and response types. -/
structure ArchivedStore.Attached {S : Type} (s : ArchivedStore S)
    (past : ArchivedRelease S) (now : ShippedRelease S) : Prop where
  epoch : s.epoch = past.epoch
  driver : ∃ r, past.epoch.releases r = past.driver
  surface : s.Old = past.Old
  archived : HEq s.archived past.observe
  current : HEq s.current now.observe

def DataAccess.Attached {S : Type} {mode : DataMode}
    (past : ArchivedRelease S) (now : ShippedRelease S) : DataAccess.{1} S mode → Prop
  | .read s migrate => s.Attached past now ∧ HEq migrate past.migrate
  | .readWrite s migrate w =>
      s.Attached past now ∧ HEq migrate past.migrate ∧ HEq w.program now.driver.program
  | .writePreserving s w _ => s.Attached past now ∧ HEq w.program now.driver.program
  | .readWritePreserving s migrate w _ =>
      s.Attached past now ∧ HEq migrate past.migrate ∧ HEq w.program now.driver.program

/-- The reviewed preparation fixes the archive chain, UTC instant, application
    contracts and interpreter. A candidate supplies a program and its proofs.
    A compatibility window never replaces the actual predecessor's execution
    model, even if the window contains no archives. -/
structure DeploymentPlan (cfg : Config) where
  frozen : FrozenSupport.{h} cfg
  policy : PddEvolution.UpdateInterface.{p}
  predecessor : frozen.support.history.getLast?.map
      (fun pin => ⟨pin.release, pin.sha256⟩) = some policy.identity.before
  atomic : policy.Program → PddEvolution.AtomicFamily.{a,b,c,d,1,f,0,h}
  provider : ∀ p, (atomic p).Context = frozen.Provider
  /-- Project the actual update machine's durable image into the storage
      observed by the reviewed current release. -/
  storage : (p : policy.Program) → (ctx : (atomic p).Context) →
    ((atomic p).model ctx).State → frozen.loaded.current.Storage
  data : (p : policy.Program) → (atomic p).Context →
    (entry : DataSupport) → entry ∈ frozen.support.data → DataAccess.{1} cfg.state entry.mode
  coexists : (p : policy.Program) → (atomic p).Context →
    (pin : ReleasePin) → pin ∈ frozen.support.concurrent → frozen.loaded.profile.Scenario

namespace DeploymentPlan

variable {cfg : Config} (plan : DeploymentPlan cfg)

def support := plan.frozen.support

def archives (program : plan.policy.Program) (context : (plan.atomic program).Context) :=
  plan.frozen.loaded.archives (cast (plan.provider program) context)

/-- Check every reachable post-switch image, even on interruption or a lost
    reply. This is independent of any policy for opening pre-switch data. -/
def PreservesInvariant (program : plan.policy.Program) : Prop :=
  ∀ context,
    let model := (plan.atomic program).model context
    ∀ world, PddEvolution.Reachable model.system world →
      (model.spec.completed world ∨ ∃ value, model.spec.after world value) →
        let image := plan.storage program context world
        let observes := plan.frozen.loaded.current.observe
        (∃ state, observes state image) ∧ ∀ state, observes state image → cfg.invariant state

structure Supported (program : plan.policy.Program) : Prop where
  predecessor : ∀ context, ∃ past ∈ plan.archives program context,
    plan.support.history.getLast? = some past.pin ∧
    HEq ((plan.atomic program).model context).previous past.epoch.model.system ∧
    HEq ((plan.atomic program).model context).cut past.epoch.exit
  invariant : plan.PreservesInvariant program
  data : ∀ context entry member,
    let access := plan.data program context entry member
    access.Required cfg.invariant ∧ ∃ past ∈ plan.archives program context, past.pin = entry.pin ∧
      access.Attached past plan.frozen.loaded.current
  concurrent : ∀ context pin (member : pin ∈ plan.support.concurrent),
    ∃ past ∈ plan.archives program context, past.pin = pin ∧
      plan.frozen.loaded.profile.check past plan.frozen.loaded.current
        (plan.coexists program context pin member)

/-- The atomicity model and both sets of obligations are indexed by the same
    program that is passed to the reviewed update interpreter. -/
def interface : PddEvolution.UpdateInterface :=
  (plan.policy.withAtomic plan.atomic).requiring plan.Supported

/-- Reject a plan for another predecessor or selection policy.
    A fresh installation uses setup and does not require any archives. -/
def validate : Except String Unit := do
  let some previous := plan.support.history.getLast?
    | throw "A migration needs an archived predecessor"
  let before := plan.policy.identity.before
  unless previous.release == before.release && previous.sha256 == before.sha256 do
    throw "Migration predecessor differs from the last archived release"
  let expected ← cfg.compatibility.resolve plan.support.asOf plan.support.history
  unless plan.support == expected do throw "Frozen compatibility pins do not match the release"

end DeploymentPlan

/-- The plan is an index supplied by the reviewed entrypoint. The implementation
    cannot change the policy while constructing a value of this type. -/
structure Migrate {cfg : Config} (plan : DeploymentPlan cfg) where
  program : plan.policy.Program
  certificate : plan.interface.Obligations program

namespace Migrate

variable {cfg : Config} {plan : DeploymentPlan cfg} (candidate : Migrate plan)

theorem supported : plan.Supported candidate.program :=
  candidate.certificate.2

theorem atomic : (plan.atomic candidate.program).Certified :=
  candidate.certificate.1.2

def checked : PddEvolution.CheckedUpdate plan.interface :=
  ⟨candidate.program, candidate.certificate⟩

def run (args : List String) : IO UInt32 := do
  match plan.validate with
  | .error message => IO.eprintln message; return 1
  | .ok () => candidate.checked.run args

end Migrate
end PddPersist
