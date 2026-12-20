import PddPersist.Evolution
import PddPersist.Rolling
import PddPersist.Migrate
import PddHttpProfile.IncludedRuntime

/-!
A deployment has exactly one concrete scheduler. Its trace determines the
input, output, actor and invocation ID of each operation, including jobs and
calls to older releases with different input, output and effect types.
-/

namespace PddHttp.Rollout
open PddCore PddPersist PddPersist.Deployment.Rolling

variable {Rev PhaseT World State Event : Type} {rs : Rev → Deployment.Release}

abbrev Input (rs : Rev → Deployment.Release) := (r : Rev) × (rs r).Input
abbrev Output (rs : Rev → Deployment.Release) := (i : Input rs) × (rs i.1).Output i.2

def invoke (version : Rev → ReleaseVersion) (c : Deployment.Call rs) : Call (Input rs) :=
  ⟨c.context version, ⟨c.revision, c.input⟩⟩

def result (c : Deployment.Call rs) (out : c.Output) : Output rs :=
  ⟨⟨c.revision, c.input⟩, out⟩

/-- A rollout only changes admission; all its actual effects and the migration
    itself are ordinary operations. No application-supplied event filter. -/
def project (version : Rev → ReleaseVersion) :
    Deployment.Observation rs PhaseT Event → List (Observation (Input rs) (Output rs) Event)
  | .admitted c => [.invoke (invoke version c)]
  | .performed c events => History.publish c.id events []
  | .failed c events => History.publish c.id events [.failed c.id]
  | .returned c out => [.reply c.id (result c out)]
  | .deployed _ => []
  | .recovered => [.recovered]
  | .interrupted actor => [.restart actor]
  | .external e => [.external e]

/-- Interpret the real world and describe which residual calls already
    committed. This last fact is logical and is not logged by the server. -/
structure View (rs : Rev → Deployment.Release) (PhaseT World State Event : Type) where
  version : Rev → ReleaseVersion
  represents : State → Deployment.Config rs PhaseT World → Prop
  committed : State → Deployment.Config rs PhaseT World →
    (f : Deployment.Frame rs) → Option f.call.Output
  action : (c : Deployment.Call rs) → State → c.Output → State → List Event → Prop
  environment : State → Event → State → Prop := fun _ _ _ => False

namespace View
variable (v : View rs PhaseT World State Event)

def slots (s : State) (a : Deployment.Config rs PhaseT World) :
    List (History.Slot (Input rs) (Output rs)) :=
  a.pending.map fun f =>
    (invoke v.version f.call, (v.committed s a f).map (result f.call))

/-- Dependent replies must belong to this exact call and revision. -/
def transaction : History.Transaction (Input rs) (Output rs) State Event :=
  fun input s out t events =>
    ∃ (c : Deployment.Call rs) (reply : c.Output), input = invoke v.version c ∧
      out = result c reply ∧ v.action c s reply t events

def Explains (a : Deployment.Config rs PhaseT World) (s : State)
    (trace : List (Deployment.Observation rs PhaseT Event))
    (b : Deployment.Config rs PhaseT World) (t : State) : Prop :=
  History.SerialTo v.environment v.transaction
    (fun n pending => n = b.nextId ∧ pending = v.slots t b)
    a.nextId (v.slots s a) s (trace.flatMap (project v.version)) t

/-- No second dispatch table, no independent initial worlds, and no reset of
    invocation IDs or outstanding work at a deployment boundary. -/
structure Linearizable (m : Deployment.Model rs PhaseT World Event) : Prop where
  inhabited : ∃ a, m.initial a
  defined : ∀ a, m.initial a → ∃ s, v.represents s a
  replay : ∀ a s, m.initial a → v.represents s a →
    ∀ trace b, Deployment.Trace m a trace b →
      ∃ t, v.Explains a s trace b t ∧ v.represents t b

theorem Linearizable.represented {v : View rs PhaseT World State Event}
    {m : Deployment.Model rs PhaseT World Event} (proof : v.Linearizable m)
    {c} (reachable : Deployment.Reach m c) : ∃ s, v.represents s c := by
  obtain ⟨a, _, root, trace⟩ := Deployment.reach_iff_evolution.mp reachable
  obtain ⟨s, before⟩ := proof.defined _ root
  obtain ⟨t, _, after⟩ := proof.replay a s root before _ c (Deployment.traceOfPrefix trace)
  exact ⟨t, after⟩

/-- An active service must be able to read every interpretation of a
    reachable world. If its projection is relational, every result must
    satisfy that edition's own reviewed surface invariant. -/
def ObservesInvariant (c : Deployment.Config rs PhaseT World)
    (service : Service Event) (observe : State → service.Surface → Prop) : Prop :=
  ∀ s, v.represents s c →
    (∃ t, observe s t) ∧ ∀ t, observe s t → service.invariant t

variable {old : Deployment.Epoch} {Old : Type}

/-- PhysicalCarry checks the input, actor, revision, code, continuation and ID.
    In addition, the same calls must remain committed with the same reply.
    A successor cannot discard a lost acknowledgement or count it twice. -/
def Carries (prev : View old.releases old.Phase old.World Old old.Event)
    (migrate : Old → State → Prop)
    (h : Deployment.Handoff old rs PhaseT World) : Prop :=
  ∀ a, Deployment.Reach old.model a → old.exit a → ∀ b, h.related a b →
    ∀ s, prev.represents s a → ∃ t, v.represents t b ∧ migrate s t ∧
      ∀ f ∈ a.pending, ∀ g ∈ b.pending, f.call.id = g.call.id →
        HEq (prev.committed s a f) (v.committed t b g)

structure Continuation (m : Deployment.Model rs PhaseT World Event)
    (prev : View old.releases old.Phase old.World Old old.Event)
    (migrate : Old → State → Prop) (h : Deployment.Handoff old rs PhaseT World)
    (admission : old.State → Deployment.Config rs PhaseT World → Prop) : Prop where
  previous : prev.Linearizable old.model
  initial : m.initial = h.starts
  transfer : h.Certified admission
  carries : v.Carries prev migrate h
  serial : v.Linearizable m

end View

/-- The same submitted program as the generated HTTP runtime. -/
def server {I O : Type} {Op : Type → Type} (handle : I → EffectProgram Op O) :
    Deployment.Release where
  Input := I
  Output := fun _ => O
  Op := Op
  run := handle

/-- A registered serving revision is the actual implementation. Each logical
    step must refine the archived or current YAML statement under its own
    surface interpretation, even when no response is delivered. -/
structure Serves (v : View rs Phase World State Event) (p : Policy rs World)
    (edition : Edition) (revision : Rev)
    (service : Service Event) (observe : State → service.Surface → Prop) : Prop where
  code : rs revision = server service.handle
  classified : ∀ input, p.edition revision input = some edition
  refines : ∀ (c : Deployment.Call rs), c.revision = revision →
    ∀ s out t events, v.action c s out t events →
      (∃ before, observe s before) ∧ ∀ before, observe s before → ∃ input reply after,
        HEq input c.input ∧ HEq reply out ∧ observe t after ∧
        service.step ⟨c.context v.version, input⟩ before reply after events

/-- Reviewed bindings for the three HTTP editions, alongside any separate
    updater or maintenance entries. The release adapter supplies this table. -/
structure Plan (rs : Rev → Deployment.Release) (World State Event : Type) where
  model : Deployment.Model rs Phase World Event
  policy : Policy rs World
  view : View rs Phase World State Event
  revision : Edition → Rev
  service : Edition → Service Event
  observe : (e : Edition) → State → (service e).Surface → Prop

namespace Plan

variable (plan : Plan rs World State Event)

structure Checked : Prop where
  healthy : plan.policy.Healthy plan.model
  serial : plan.view.Linearizable plan.model
  serves : ∀ e, Serves plan.view plan.policy e (plan.revision e) (plan.service e) (plan.observe e)
  complete : ∀ r i e, plan.policy.edition r i = some e → r = plan.revision e

/-- Use as the co-running obligation of a rolling deployment. The archived
    epoch and revision are supplied by the protected edition adapter. -/
structure Coexists (old : Deployment.Epoch) (r : old.Revision)
    {Old : Type} (prev : View old.releases old.Phase old.World Old old.Event)
    (migrate : Old → State → Prop) (h : Deployment.Handoff old rs Phase World)
    (admission : old.State → Deployment.Config rs Phase World → Prop) : Prop
    extends plan.Checked where
  original : rs (plan.revision .original) = old.releases r
  continues : plan.view.Continuation plan.model prev migrate h admission

/-- For physical one-shot migrations, include the actual durable marker
    laws. Every cutover then has exactly the required commit count, even
    across lost replies, crashes and retries of the same key. -/
structure Migrates {Key : Type} (job : Deployment.OneShot rs Key World Event)
    (key : Key) : Prop extends plan.Checked where
  valid : job.Valid plan.model
  marker : ∀ c, Deployment.Reach plan.model c → plan.policy.migrated c.world →
    job.applied key c.world = true

theorem Migrates.once {plan : Plan rs World State Event} {Key : Type}
    {job : Deployment.OneShot rs Key World Event} {key : Key}
    (proof : plan.Migrates job key) {c d trace} (reached : Deployment.Reach plan.model c)
    (path : Deployment.Trace plan.model c trace d) (cut : plan.model.rollout d .mixed23) :
    (job.applied key c.world).toNat + job.commitCount key trace = 1 :=
  proof.healthy.toChecked.cutoverCommits job key proof.valid proof.marker reached path cut

end Plan

/-- A reviewed adapter supplies a scheduler, a handoff and a durable job.
    The old and current services, code and epoch are checked against the
    actual declarations selected by the loader. -/
structure Scenario where
  Revision : Type
  releases : Revision → Deployment.Release
  World : Type
  State : Type
  Event : Type
  plan : Plan releases World State Event
  old : Deployment.Epoch
  revision : old.Revision
  Old : Type
  previous : View old.releases old.Phase old.World Old old.Event
  translate : Old → State → Prop
  handoff : Deployment.Handoff old releases Phase World
  admission : old.State → Deployment.Config releases Phase World → Prop
  Key : Type
  job : Deployment.OneShot releases Key World Event
  key : Key

/-- A draining server still owns its outstanding requests. The new
    invariant starts at the durable migration commit, even if the reply
    was lost or cutover has yet to start. A fresh current server is
    covered by liveness even when no migration was needed. -/
def Scenario.Preserves (sc : Scenario) : Prop :=
  ∀ c, Deployment.Reach sc.plan.model c → ∀ e,
    (c.phase.live e ∨ (e = .current ∧ sc.job.applied sc.key c.world = true)) →
    sc.plan.view.ObservesInvariant c (sc.plan.service e) (sc.plan.observe e)

structure Scenario.Valid {S : Type} (past : ArchivedRelease S) (now : ShippedRelease S)
    (sc : Scenario) : Prop where
  previousEpoch : sc.old = past.epoch
  previousDriver : sc.old.releases sc.revision = past.driver
  previousService : past.service = some (publishService (sc.plan.service .original))
  currentDriver : sc.releases (sc.plan.revision .current) = now.driver
  currentService : now.service = some (publishService (sc.plan.service .current))
  oldSurface : (sc.plan.service .original).Surface = past.Old
  currentSurface : (sc.plan.service .current).Surface = S
  coexists : sc.plan.Coexists sc.old sc.revision sc.previous sc.translate sc.handoff sc.admission
  migrates : sc.plan.Migrates sc.job sc.key
  preserves : sc.Preserves

/-- Selected by load_archives when the release publishes an HTTP service. -/
def profile (S : Type) : DeploymentProfile S where
  Scenario := Scenario
  check := Scenario.Valid

/-- Select an obligation *from an accepted update*. There is no second
    dispatch table or independently chosen set of starting worlds for HTTP. -/
structure DeploymentCheck where
  cfg : PddPersist.Config
  deployment : DeploymentPlan.{u₁,u₂,u₃,u₄,u₅,u₆,u₇} cfg
  update : Migrate deployment
  context : (deployment.atomic update.program).Context
  pin : ReleasePin
  selected : pin ∈ deployment.support.concurrent
  http : deployment.frozen.loaded.profile = profile cfg.state

namespace DeploymentCheck
variable (d : DeploymentCheck)

def scenario : Scenario :=
  cast (congrArg DeploymentProfile.Scenario d.http)
    (d.deployment.coexists d.update.program d.context d.pin d.selected)

private theorem transport {S : Type} (past : ArchivedRelease S) (now : ShippedRelease S)
    {p q : DeploymentProfile S} (eq : p = q) (sc : p.Scenario) (valid : p.check past now sc) :
    q.check past now (cast (congrArg DeploymentProfile.Scenario eq) sc) := by
  cases eq
  exact valid

theorem verified :
    ∃ past ∈ d.deployment.archives d.update.program d.context, past.pin = d.pin ∧
      Scenario.Valid past d.deployment.frozen.loaded.current d.scenario := by
  obtain ⟨past, member, pin, proof⟩ := d.update.supported.concurrent d.context d.pin d.selected
  exact ⟨past, member, pin, transport _ _ d.http _ proof⟩

theorem checked : d.scenario.plan.Checked := by
  obtain ⟨_, _, _, proof⟩ := d.verified
  exact proof.coexists.toChecked

/-- Application-specific predicates evaluated on the very same histories
    as the deployment. Denials must preserve the entire logical state. -/
structure Rules where
  authorized : Deployment.Call d.scenario.releases → d.scenario.State → Prop
  invariant : d.scenario.State → Prop

structure Ready (rules : d.Rules) (service : Service Event) (denied : service.Output → Prop)
    (selected : List SpecGenerator) : Prop where
  endpoint : HEq (d.scenario.plan.service .current) service
  authorization : .authorization ∈ selected →
    ∀ (c : Deployment.Call d.scenario.releases) s out t events, c.revision = d.scenario.plan.revision .current →
      d.scenario.plan.view.action c s out t events → ¬rules.authorized c s →
      t = s ∧ events = [] ∧ ∃ reply, HEq reply out ∧ denied reply
  invariant : .invariant ∈ selected →
    ∀ c, Deployment.Reach d.scenario.plan.model c →
      ∀ s, d.scenario.plan.view.represents s c → rules.invariant s
  recovery : .recovery ∈ selected →
    ∀ c, Deployment.Reach d.scenario.plan.model c → ∀ s, d.scenario.plan.view.represents s c →
      (∃ w, d.scenario.plan.model.recover c.world w) ∧
      (∀ w, d.scenario.plan.model.recover c.world w →
        d.scenario.plan.view.represents s { c with world := w, pending := [] })

/-- The registered service includes the predicate generated from the
    reviewed config. A model-specific Rules.invariant cannot replace it. -/
def Preserves (service : Service Event) : Prop :=
  HEq (d.scenario.plan.service .current) service ∧ d.scenario.Preserves

theorem Ready.preserves {d : DeploymentCheck} {rules : d.Rules} {service : Service Event}
    {denied : service.Output → Prop} {selected : List SpecGenerator}
    (ready : d.Ready rules service denied selected) : d.Preserves service := by
  obtain ⟨_, _, _, valid⟩ := d.verified
  exact ⟨ready.endpoint, valid.preserves⟩

end DeploymentCheck

def denied {R : Type} [HasStatus R] (out : StatusSpec.Output R) : Prop :=
  ∃ reply, out = .ok { response := reply } ∧
    (httpStatus reply = .unauthorized ∨ httpStatus reply = .forbidden)

end PddHttp.Rollout
