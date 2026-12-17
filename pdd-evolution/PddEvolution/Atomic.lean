import PddEvolution.History

namespace PddEvolution

universe u v w x y z r t

/-- The reviewed public alphabet includes client calls, replies, administrative
    operations and external effects. The remaining constructors describe replies
    to attempts at *one and the same* logical update. -/
inductive UpdateOutcome (Obs : Type z) where
  | ordinary (value : Obs)
  | success
  | notApplied
  | unknown
  deriving DecidableEq, Repr

inductive AtomicState (Old : Type w) (New : Type x) where
  | before (state : Old)
  | after (state : New)

variable {S : Type u} {E : Type v} {Old : Type w} {New : Type x} {Obs : Type z} {sys : System S E}

/-- The correspondence includes the durable image and outstanding work.
    Silent ordinary operations are specified with `none`. Healthy operation
    restricts the actual machine's steps, never its admissible starting states. -/
structure AtomicSpec (sys : System S E) (Old : Type w) (New : Type x) (Obs : Type z) where
  before : S → Old → Prop
  after : S → New → Prop
  oldStep : Old → Option Obs → Old → Prop
  newStep : New → Option Obs → New → Prop
  migrate : Old → New → Prop
  observe : E → List (UpdateOutcome Obs)
  completed : S → Prop
  healthy : S → E → S → Prop
  fair : InfiniteRun sys → Prop

variable (spec : AtomicSpec sys Old New Obs)

def AtomicSpec.healthySystem : System S E where
  initial := sys.initial
  step a e b := sys.step a e b ∧ spec.healthy a e b

def AtomicSpec.policy : ProgressPolicy sys where
  assumeStart _ := True
  permittedExit _ := False
  target := spec.completed
  fair := spec.fair

def AtomicSpec.matchesState (s : S) : AtomicState Old New → Prop
  | .before x => spec.before s x ∧ ¬spec.completed s
  | .after y => spec.after s y

/-- The sole transition between representations is the approved migration.
    Success requires a prior switch, definite non-application requires none,
    and a lost response is compatible with either. A retry can acknowledge
    the same switch, but cannot take another one. -/
inductive AtomicTrace :
    AtomicState Old New → List (UpdateOutcome Obs) → AtomicState Old New → Prop where
  | nil (state) : AtomicTrace state [] state
  | old (op : spec.oldStep x observation y) (tail : AtomicTrace (.before y) rest final) :
      AtomicTrace (.before x) (observation.toList.map .ordinary ++ rest) final
  | new (op : spec.newStep x observation y) (tail : AtomicTrace (.after y) rest final) :
      AtomicTrace (.after x) (observation.toList.map .ordinary ++ rest) final
  | switch (approved : spec.migrate x y) (tail : AtomicTrace (.after y) rest final) :
      AtomicTrace (.before x) rest final
  | success (tail : AtomicTrace (.after x) rest final) :
      AtomicTrace (.after x) (.success :: rest) final
  | notApplied (tail : AtomicTrace (.before x) rest final) :
      AtomicTrace (.before x) (.notApplied :: rest) final
  | unknown (tail : AtomicTrace state rest final) :
      AtomicTrace state (.unknown :: rest) final

/-- One abstract execution explains all cuts of a concrete execution at
    once. After a crash the explanation must continue from the same state.
    An implementation may use any number of hidden steps. -/
def AtomicSpec.explains : AtomicState Old New → List (E × S) → Prop
  | _, [] => True
  | x, (event, next) :: tail =>
    ∃ y, AtomicTrace spec x (spec.observe event) y ∧ spec.matchesState next y ∧
      AtomicSpec.explains y tail

structure AtomicSafety : Prop where
  roots : ∀ s, sys.initial s → ∃ x, spec.matchesState s (.before x)
  explain : ∀ s, sys.initial s → ∀ x, spec.before s x →
    ∀ steps, Walk sys s steps → spec.explains (.before x) steps

/-- A sufficient local proof rule. The contract itself only requires an
    explanation per execution, so the simulation need not be forward. -/
theorem AtomicSafety.ofSteps
    (roots : ∀ s, sys.initial s → ∃ x, spec.matchesState s (.before x))
    (advance : ∀ {a e b x}, Reachable sys a → spec.matchesState a x → sys.step a e b →
      ∃ y, AtomicTrace spec x (spec.observe e) y ∧ spec.matchesState b y) :
    AtomicSafety spec where
  roots := roots
  explain := by
    have explain {s steps} (walk : Walk sys s steps) :
        ∀ x, Reachable sys s → spec.matchesState s x → spec.explains x steps := by
      induction walk with
      | nil => exact fun _ _ _ => trivial
      | cons step _ ih =>
        intro x reached related
        obtain ⟨y, trace, next⟩ := advance reached related step
        exact ⟨y, trace, next, ih y (reached.next step) next⟩
    intro s initial x related steps walk
    obtain ⟨_, _, incomplete⟩ := roots s initial
    exact explain walk (.before x) ⟨s, [], initial, .nil s⟩ ⟨related, incomplete⟩

/-- Fixed obligations for the entire shipped update. No user-supplied
    assumption can restrict the initial domain of the progress checks.
    Every interrupted prefix must still admit a healthy completion. -/
structure AtomicUpdate (sys : System S E) (spec : AtomicSpec sys Old New Obs) : Prop where
  safety : AtomicSafety spec
  progress : StableProgress sys spec.policy
  nonvacuous : Nonvacuous sys spec.policy
  recoverable : ∀ s, Reachable sys s →
    ∃ events t, Prefix spec.healthySystem s events t ∧ spec.completed t
  reports : ∀ s, sys.initial s → ∃ events t, Prefix spec.healthySystem s events t ∧
    spec.completed t ∧ UpdateOutcome.success ∈ events.flatMap spec.observe

/-- The initial states are *computed* from the preceding system. The next
    release can use `system` as its own predecessor, including when the
    surface specification has not changed. -/
structure AtomicModel where
  Previous : Type y
  PreviousEvent : Type r
  State : Type u
  Event : Type v
  Old : Type w
  New : Type x
  Obs : Type z
  previous : System Previous PreviousEvent
  cut : Previous → Prop
  carry : Previous → State → Prop
  step : State → Event → State → Prop
  spec : AtomicSpec (previous.continueFrom cut carry step) Old New Obs

def AtomicModel.system (m : AtomicModel) : System m.State m.Event :=
  m.previous.continueFrom m.cut m.carry m.step

structure AtomicModel.Certified (m : AtomicModel) : Prop where
  coverage : m.previous.CoversCut m.cut m.carry
  update : AtomicUpdate m.system m.spec

/-- Quantify over all supported provider interpretations. An empty type of
    providers must not discharge the deployment certificate by vacuity. -/
structure AtomicFamily where
  Context : Type t
  nonempty : Nonempty Context
  model : Context → AtomicModel.{u,v,w,x,y,z,r}

def AtomicFamily.single (m : AtomicModel) : AtomicFamily :=
  ⟨Unit, ⟨()⟩, fun _ => m⟩

def AtomicFamily.Certified (family : AtomicFamily) : Prop :=
  ∀ context, (family.model context).Certified

end PddEvolution
