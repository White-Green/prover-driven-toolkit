import PddEvolution.Controller
import PddEvolution.Contract
import PddEvolution.History
import PddEvolution.Runtime

namespace PddEvolution.CoreTest

inductive Message where
  | ackLost | activated | client | oldWrite | staleWrite | fenced
  deriving DecidableEq, Repr

structure Store where
  updated : Bool
  pending : Bool
  deriving DecidableEq, Repr

inductive Command : Type → Type where
  | activate : Command Unit

private def arrival (fence : Bool) (w : Store) : Message :=
  if w.updated then (if fence then .fenced else .staleWrite) else .oldWrite

private def host (fence : Bool) : Platform Command Store Message where
  initial := fun w => w.updated = false
  perform := fun op w _ es w' => match op with
    | .activate => es = [.activated] ∧ w' = {w with updated := true}
  application := fun w es w' => es = [.client] ∧ w' = w
  environment := fun w es sig w' =>
    w.pending = true ∧ es = [arrival fence w] ∧ sig = .preserve ∧ w' = {w with pending := false}

private def install : Controller Command Bool Unit where
  initial := false
  tick := fun active => if active then .stop () else .perform .activate (fun _ => true)

private def instructionClean {instruction : Instruction Command Bool Unit}
    (step : Instruction.Step (host true) instruction w es next) : Message.staleWrite ∉ es := by
  cases step with
  | @perform opType op w response events after next h =>
    cases op
    obtain ⟨rfl, _⟩ := h
    decide
  | delay | stop => simp

private theorem stepClean (step : Platform.Step (host true) install s turn t) :
    Message.staleWrite ∉ turn.events := by
  cases step with
  | application h => obtain ⟨rfl, _⟩ := h; decide
  | @environment w es sig after status h =>
    obtain ⟨_, rfl, _, _⟩ := h
    cases state : w.updated <;> simp [Turn.events, arrival, state]
  | controller h => exact instructionClean h
  | interrupted _ h => exact False.elim h

/-- A delayed request cannot write through the new generation, no matter
    when applications, installation, and delivery are scheduled. -/
theorem fencedUpgradeSafe : Safety ((host true).system install) Turn.events (Message.staleWrite ∉ ·) := by
  intro a es b initial path
  clear initial
  induction path with
  | nil => simp
  | cons step _ ih =>
    intro present
    rcases List.mem_append.mp present with head | tail
    · exact stepClean step head
    · exact ih tail

private def oldSystem : System Unit Message where
  initial := fun _ => True
  step := fun _ event _ => event = .ackLost

private def boundary : Boundary oldSystem Bool (Config Store Bool Unit) where
  possible := fun _ steps pending => pending = false ∨ Message.ackLost ∈ steps.map Prod.fst
  represents := fun pending next => next = ⟨⟨false, pending⟩, .running false⟩

theorem hiddenDeliveryCovered : boundary.Coverage where
  inhabited := fun _ _ _ _ => ⟨false, Or.inl rfl⟩
  represented := fun _ _ actual _ _ _ => ⟨⟨⟨false, actual⟩, .running false⟩, rfl⟩

private abbrev afterLoss : List (Message × Unit) := [(.ackLost, ())]
private theorem oldLost : Walk oldSystem () afterLoss := .cons rfl (.nil ())

/-- Both concrete queues were compatible with the same old acknowledgement.
    Restricting the image to an empty queue discards a reachable error. -/
theorem bothCarried :
    boundary.atCut ⟨⟨false,false⟩, .running false⟩ ∧ boundary.atCut ⟨⟨false,true⟩, .running false⟩ :=
  ⟨⟨(), afterLoss, false, trivial, oldLost, Or.inl rfl, rfl⟩,
   ⟨(), afterLoss, true, trivial, oldLost, Or.inr (by decide), rfl⟩⟩

private def discardsPending : Boundary oldSystem Bool (Config Store Bool Unit) :=
  { boundary with represents := fun pending next => pending = false ∧ boundary.represents pending next }

theorem missingCarryoverRejected : ¬ discardsPending.Coverage := by
  intro covered
  obtain ⟨_, impossible, _⟩ := covered.represented () afterLoss true trivial oldLost (Or.inr (by decide))
  contradiction

theorem unfencedUpgradeUnsafe :
    ¬ HistoricalSafety boundary ((host false).Step install) (fun x => [x]) Turn.events
      (Message.staleWrite ∉ ·) := by
  intro safe
  let a : Config Store Bool Unit := ⟨⟨false,true⟩, .running false⟩
  let b : Config Store Bool Unit := ⟨⟨true,true⟩, .running true⟩
  let c : Config Store Bool Unit := ⟨⟨true,false⟩, .running true⟩
  have activate : (host false).Step install a (.controller [.activated]) b :=
    .controller (.perform (op := Command.activate) (response := ()) ⟨rfl,rfl⟩)
  have deliver : (host false).Step install b (.environment [.staleWrite]) c :=
    .environment (signal := .preserve) ⟨rfl,rfl,rfl,rfl⟩
  have contradiction := safe () afterLoss true a _ c trivial oldLost (Or.inr (by decide)) rfl
    (.cons activate (.cons deliver (.nil _)))
  exact contradiction (by decide)

private def waiting : Controller Command Bool Unit := ⟨false, fun l => .delay l⟩
private abbrev idleSys := (host true).system waiting
private def idle : Config Store Bool Unit := ⟨⟨false,false⟩, .running false⟩

private def alternating : InfiniteRun idleSys where
  state := fun _ => idle
  event := fun n => if n % 2 = 0 then .application [.client] else .controller []
  valid := by
    intro n
    split
    · exact .application ⟨rfl,rfl⟩
    · exact .controller .delay

private def scheduled (turn : Turn Message) (run : InfiniteRun idleSys) : Prop :=
  WeakFair run (fun _ => True) (fun _ e _ => e = turn)

private def policy : ProgressPolicy idleSys where
  assumeStart := fun _ => True
  fair := fun r => scheduled (.application [.client]) r ∧ scheduled (.controller []) r
  target := fun c => c.world.updated = true
  permittedExit := fun c => c.control = .stopped ()

private theorem alternatingFair : policy.fair alternating := by
  constructor
  · intro n _
    refine ⟨2 * n, by omega, ?_⟩
    simp [alternating]
  · intro n _
    refine ⟨2 * n + 1, by omega, ?_⟩
    simp [alternating]

/-- Normal traffic keeps succeeding and the updater is scheduled infinitely
    often. A controller that always defers still fails its rollout contract. -/
theorem waitOnlyFails : ¬ Progress idleSys policy := by
  intro progress
  obtain ⟨n, reached⟩ := progress idle ⟨rfl,rfl⟩ trivial (.infinite alternating rfl) alternatingFair
  rcases reached with target | exited <;> contradiction

private def blocked : System Bool Unit := ⟨fun s => s = false, fun _ _ _ => False⟩
private def blockedPolicy : ProgressPolicy blocked :=
  ⟨fun _ => True, fun _ => False, (· = true), fun _ => False⟩

theorem finiteDeadlockFails : ¬ Progress blocked blockedPolicy := by
  intro progress
  have outcome := progress false rfl trivial (.finite [] (.nil _) (fun _ _ h => h)) trivial
  simp [MaximalRun.eventually, blockedPolicy] at outcome

private def counter : System Nat Unit := ⟨(· = 0), fun s _ t => t = s+1⟩
private def transient : ProgressPolicy counter := ⟨fun _ => True, fun _ => True, (· = 1), fun _ => False⟩
private def countFrom (k : Nat) : InfiniteRun counter :=
  ⟨fun n => k+n, fun _ => (), fun _ => rfl⟩

theorem finitePrefixHasFairFuture : Nonvacuous counter transient := by
  refine ⟨⟨0,rfl,trivial⟩, ?_⟩
  intro s _ _ steps walk
  let tail := countFrom (endState s steps)
  let extended := walk.prependInfinite tail rfl
  exact ⟨.infinite extended.val extended.property, walk.prependInfinite_extends tail rfl, trivial⟩

theorem transientTargetReached : Progress counter transient := by
  intro s initial _ run _
  change s = 0 at initial
  cases run with
  | finite xs valid ended => exact False.elim (ended () _ rfl)
  | infinite stream starts =>
    refine ⟨1, Or.inl ?_⟩
    change stream.state 1 = 1
    have step := stream.valid 0
    change stream.state 1 = stream.state 0 + 1 at step
    rw [step, starts, initial]

theorem transientTargetDoesNotPersist : ¬ StableProgress counter transient := by
  intro stable
  rcases stable 0 rfl trivial (.infinite (countFrom 0) rfl) trivial with persistent | exit
  · obtain ⟨n, always⟩ := persistent
    have wrong := always (n+2) (by omega)
    change 0 + (n+2) = 1 at wrong
    omega
  · obtain ⟨n, always⟩ := exit
    exact always n (Nat.le_refl _)

end PddEvolution.CoreTest
