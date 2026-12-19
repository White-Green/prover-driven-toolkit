import PddPersist.Migrate
import PddEvolution.OneShot
import ReleaseHistory.E_current.App

open ReleaseHistory.E_old.App ReleaseHistory.E_current.App

open PddPersist PddEvolution

private def cfg : PddPersist.Config where
  state := Nat
  compatibility := { data := [⟨.previous 1, .readWritePreserving⟩], concurrent := .months 1 }

private def archives := PddPersist.load_archives cfg

private def noCompatibility : PddPersist.Config where
  state := Nat
  compatibility := { data := [], concurrent := .previous 0 }

private def minimal := PddPersist.load_archives noCompatibility
example : minimal.support.data = [] ∧ minimal.support.concurrent = [] := ⟨rfl, rfl⟩
example : (minimal.loaded.archives ()).map (·.pin) = minimal.support.history.drop 1 := rfl

private def readAll : PddPersist.Config where
  state := Nat
  compatibility := { data := [⟨.all, .read⟩], concurrent := .previous 0 }

private def allArchives := PddPersist.load_archives_with readAll (ctx : Nat × Unit) [ctx.1]
example (n : Nat) : (allArchives.loaded.archives (n, ())).map (·.epoch) = [oldFor n, old] := rfl
example : (allArchives.loaded.archives (0, ())).map (·.pin) = allArchives.support.history := rfl

-- Both selections include only the newest of the two verified releases.
example : archives.support.data.length = 1 := rfl
example : archives.support.concurrent.length = 1 := rfl

private def newest := archives.support.history.getLast (by decide)

example : archives.support.data = [⟨newest, .readWritePreserving⟩] := rfl

private def job (delta : Nat) : PddEvolution.OneShot Nat Nat Unit where
  ordinaryOld := increment
  ordinaryNew := increment
  convert n m := m = n + delta
  approved n m := m = n + 1

private def store (delta : Nat) : ArchivedStore Nat where
  epoch := old
  Old := Nat
  archived n data := n = legacy data
  current n data := n = readNew delta data

private def write (delta : Nat) : (store delta).Writer where
  Action := StateM Image
  model := PddCore.stateMExecutionModel Image
  sameStore := rfl
  program := {
    Request := Unit
    Response := fun _ => Unit
    run := fun _ data => ((), .after (legacy data + delta)) }
  valid _ request := request = ()
  outcome _ _ := .success
  post n _ _ value := value = Nat.succ n

-- Run the actual effect program. Its only operation increments the image.
private def shippedWrite (delta : Nat) : (store delta).Writer.{1} where
  Action := PddCore.EffectProgram Id
  model := {
    State := Image
    Trace := List Unit
    runs := fun p before reply after trace =>
      PddCore.EffectProgram.run (m := StateM Image)
        (fun op data => (op, .after (legacy data + delta))) p before = (reply, after) ∧ trace = [] }
  sameStore := rfl
  program := ReleaseHistory.E_current.App.driver.program
  valid _ req := req = ()
  outcome _ _ := .success
  post n _ _ value := value = Nat.succ n

private def access (delta : Nat) (entry : DataSupport) (member : entry ∈ archives.support.data) :
    DataAccess.{1} Nat entry.mode := by
  have eq : entry = ⟨newest, .readWritePreserving⟩ := List.mem_singleton.mp member
  subst entry
  exact .readWritePreserving (store delta) (job delta).approved (shippedWrite delta) Eq

private theorem seed : (store 1).Image (.before 0) :=
  ⟨⟨(), (0 : Nat), [], 0⟩, .initial rfl, rfl, rfl⟩

private theorem valid : (DataAccess.readWritePreserving (store 1) (job 1).approved (shippedWrite 1) Eq).Required := by
  refine ⟨⟨⟨_, seed⟩, fun image _ => ⟨legacy image, rfl⟩⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨c, _, _, rfl⟩ _ rfl
    exact ⟨⟨_, rfl⟩, fun _ h => h⟩
  · exact fun _ _ _ _ => ⟨(), rfl⟩
  · exact fun before _ _ _ _ _ => ⟨(), .after (legacy before + 1), ⟨[], rfl, rfl⟩, rfl⟩
  · rintro before _ _ rfl _ _ reply after ⟨_, run, _⟩
    change (((), AtomicState.after (legacy before + 1)) : Unit × Image) = (reply, after) at run
    cases run
    refine ⟨⟨_, rfl⟩, fun _ h => h, ?_⟩
    intro compat member
    cases Option.some.inj member
    exact ⟨⟨_, rfl⟩, fun _ h _ g => h.trans g.symm⟩

-- The same candidate can supply write-only support independently of its
-- initial read. Preserving a write does not justify the wrong migration.
example : (DataAccess.writePreserving (store 1) (shippedWrite 1) Eq).Required :=
  ⟨valid.1, valid.2.2⟩

example : ¬ (DataAccess.read (store 1) Eq).Required := by
  intro claim
  have wrong : (0 : Nat) = 1 := (claim.2 _ seed (0 : Nat) rfl).2 1 rfl
  contradiction

-- A successful read/write proof alone cannot establish an incompatible
-- legacy view. Old and new readers both see 1 after this write.
example : ¬ (DataAccess.readWritePreserving (store 1) (job 1).approved (write 1)
    (fun oldValue value => value = Nat.succ oldValue)).Required := by
  intro claim
  have written := claim.2.2.sound _ (.archived seed) (0 : Nat) rfl () rfl () (.after 1) ⟨[], rfl, rfl⟩
  have preserved := written.2.2 _ rfl
  have wrong : (1 : Nat) = 2 := preserved.2 (1 : Nat) rfl 1 rfl
  contradiction

-- An execution model with no successful run cannot prove support by vacuity.
private def blocked : (store 1).Writer :=
  { write 1 with
    model := { PddCore.stateMExecutionModel Image with runs := fun _ _ _ _ _ => False }
    sameStore := rfl }

example : ¬ (DataAccess.readWrite (store 1) (job 1).approved blocked).Required := by
  intro claim
  obtain ⟨_, _, ⟨_, impossible⟩, _⟩ := claim.2.2.progress _ seed (0 : Nat) rfl () rfl
  exact impossible

-- A first write that passes but corrupts the second image is insufficient.
private def corrupt : (store 1).Writer :=
  { write 1 with
    program := { (write 1).program with run := fun _ data =>
      ((), .after (match data with | .before n => n + 1 | .after _ => 0)) } }

example : ¬ (store 1).Writable corrupt (some Eq) := by
  intro claim
  have first : (store 1).AfterWrites corrupt (.after 1) :=
    @ArchivedStore.AfterWrites.next Nat (store 1) corrupt (.before 0) (0 : Nat) () () (.after 1)
      (.archived seed) rfl rfl ⟨[], rfl, rfl⟩
  have second := claim.sound _ first (1 : Nat) rfl () rfl () (.after 0) ⟨[], rfl, rfl⟩
  have wrong : (0 : Nat) = 2 := second.2.1 0 rfl
  contradiction

-- A write-only importer cannot read its starting image. An abort or lost
-- acknowledgement may leave it unchanged. A lost reply can also commit.
private def importer : ArchivedStore Nat :=
  { store 1 with current := fun value data => data = .after value }

private inductive Attempt where | done | rejected | lostBefore | lostAfter

private def perform (attempt : Attempt) (before : Image) : WriteOutcome × Image :=
  let after : Image := .after (legacy before + 1)
  match attempt with
  | .done => (.success, after)
  | .rejected => (.notApplied, before)
  | .lostBefore => (.unknown, before)
  | .lostAfter => (.unknown, after)

private def importerWrite : importer.Writer where
  Action α := Attempt → StateM Image α
  model := {
    State := Image
    Trace := Attempt
    runs := fun program before reply after attempt => program attempt before = (reply, after) }
  sameStore := rfl
  program := { Request := Unit, Response := fun _ => WriteOutcome, run := fun _ => perform }
  valid _ req := req = ()
  outcome _ reply := reply
  post n _ _ value := value = Nat.succ n

example : (DataAccess.writePreserving importer importerWrite Eq).Required := by
  refine ⟨⟨⟨.before 0, seed⟩, fun image _ => ⟨legacy image, rfl⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun _ _ _ _ => ⟨(), rfl⟩
  · exact fun before _ _ _ _ _ => ⟨.success, .after (legacy before + 1), ⟨.done, rfl⟩, rfl⟩
  · rintro before _ _ rfl req _ reply after ⟨attempt, run⟩
    change perform attempt before = (reply, after) at run
    have committed (outcome : WriteOutcome) :
        importer.committed importerWrite (some Eq) (legacy before) req outcome
          (.after (legacy before + 1)) := by
      refine ⟨⟨_, rfl⟩, ?_, ?_⟩
      · intro value h
        exact (AtomicState.after.inj h).symm
      · intro compat member
        cases Option.some.inj member
        exact ⟨⟨_, rfl⟩, fun _ h _ g => h.trans (AtomicState.after.inj g)⟩
    cases attempt <;> cases run
    · exact committed .success
    · rfl
    · exact .inl rfl
    · exact .inr (committed .unknown)

private def plan : DeploymentPlan cfg where
  frozen := archives
  policy :=
    { identity := ⟨⟨newest.release, newest.sha256⟩, [], "current", "test"⟩
      Program := Nat
      Obligations := fun delta => delta = 1
      execute := fun delta args => do
        let [arg] := args | return 1
        let some n := arg.toNat? | return 1
        IO.println s!"migrated {n + delta}"
        return 0 }
  predecessor := rfl
  atomic delta := .single ((job delta).model old.model.system old.exit source)
  provider _ := rfl
  data delta _ := access delta
  coexists delta _ pin _ := ⟨pin = newest ∧ ∀ n, (n + 1) + delta = (n + delta) + 1⟩

private def migration : Migrate plan where
  program := (1 : Nat)
  certificate := by
    refine ⟨⟨rfl, fun _ => ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · let zero : old.State := ⟨(), (0 : Nat), [], 0⟩
      exact (job 1).certified old.model.system old.exit source
        ⟨zero, ⟨zero, [], rfl, .nil _⟩, rfl⟩ (fun p _ _ => ⟨p.world, rfl⟩)
        (fun n => ⟨n + 1, rfl⟩) (fun _ _ => id)
    · exact fun _ => ⟨_, .head _, rfl, HEq.rfl, HEq.rfl⟩
    · intro _ entry member
      have eq : entry = ⟨newest, .readWritePreserving⟩ := List.mem_singleton.mp member
      subst entry
      exact ⟨valid, _, .head _, rfl, ⟨rfl, ⟨(), rfl⟩, rfl, HEq.rfl, HEq.rfl⟩, HEq.rfl, HEq.rfl⟩
    · intro _ pin member
      have eq : pin = newest := List.mem_singleton.mp member
      subst pin
      exact ⟨_, .head _, rfl, rfl, fun _ => rfl⟩

-- The same read/write theorem cannot certify a different migration or
-- executable, even when its surface and result types coincide.
private def past := (archives.loaded.archives ()).head (by decide)
private def now := archives.loaded.current

example : ¬ (DataAccess.read { store 1 with archived := fun _ _ => True }
    (job 1).approved).Attached past now := by
  intro h
  have same : (fun (_ : Nat) (_ : Image) => True) = (store 1).archived :=
    eq_of_heq h.1.archived
  have bad : (1 : Nat) = 0 := (congrFun (congrFun same 1) (.before 0)).mp trivial
  contradiction

example : ¬ (DataAccess.read (store 1) Eq).Attached past now := by
  intro h
  have wrong : (@Eq Nat) = (job 1).approved := eq_of_heq h.2
  have impossible : (0 : Nat) = 1 := (congrFun (congrFun wrong 0) 0).mp rfl
  contradiction

private def other : (store 1).Writer.{1} :=
  { shippedWrite 1 with program := { (shippedWrite 1).program with run := fun _ => .pure () } }

example : ¬ (DataAccess.writePreserving (store 1) other Eq).Attached past now := by
  intro h
  have same : other.program = ReleaseHistory.E_current.App.driver.program := eq_of_heq h.2
  let called (p : PddCore.Program (PddCore.EffectProgram Id)) :=
    ∃ i, match p.run i with | .pure _ => False | .call _ _ => True
  have bad : called other.program := (congrArg called same).mpr ⟨(), trivial⟩
  obtain ⟨_, impossible⟩ := bad
  exact impossible

def main := PddPersist.Migrate.run migration
