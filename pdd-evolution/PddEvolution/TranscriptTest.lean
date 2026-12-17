import PddEvolution.Refinement

namespace PddEvolution.TranscriptTest

/-- An updater submits a single public log entry and terminates. The two
    initial worlds differ only in a stored secret bit. -/
def update (log : Bool → Bool) : System (Option Bool) Bool where
  initial s := ∃ secret, s = some secret
  step s entry t := ∃ secret, s = some secret ∧ entry = log secret ∧ t = none

def firstEntry (run : MaximalRun (update log) s) : Option Bool :=
  match run with
  | .finite steps _ _ => steps.head?.map Prod.fst
  | .infinite stream _ => some (stream.event 0)

theorem firstEntryFromSecret (log : Bool → Bool) (secret : Bool)
    (run : MaximalRun (update log) (some secret)) : firstEntry run = some (log secret) := by
  cases run with
  | finite steps valid dead =>
    cases valid with
    | nil => exact (dead (log secret) none ⟨secret,rfl,rfl,rfl⟩).elim
    | cons step _ =>
      obtain ⟨_, eq, rfl, rfl⟩ := step
      cases eq
      rfl
  | infinite stream start =>
    obtain ⟨_, eq, entry, _⟩ := stream.valid 0
    rw [start] at eq
    cases eq
    exact congrArg some entry

def logPrivacy (log : Bool → Bool) := Hypercontract (update log) Bool
  (fun _ _ => True) (fun _ runs => firstEntry (runs false) = firstEntry (runs true))

example : logPrivacy (fun _ => false) := by
  intro starts runs root _
  obtain ⟨a, ha⟩ := root false
  obtain ⟨b, hb⟩ := root true
  have entry (s : Option Bool) (secret : Bool) (h : s = some secret)
      (r : MaximalRun (update (fun _ => false)) s) : firstEntry r = some false := by
    subst s
    exact firstEntryFromSecret _ _ r
  exact (entry _ a ha (runs false)).trans (entry _ b hb (runs true)).symm

def completed (secret : Bool) : MaximalRun (update id) (some secret) :=
  .finite [(secret,none)] (.cons ⟨secret,rfl,rfl,rfl⟩ (.nil _))
    (fun _ _ ⟨_, impossible, _⟩ => by cases impossible)

example : ¬ logPrivacy id := by
  intro secure
  have eq := secure some completed (fun secret => ⟨secret,rfl⟩) trivial
  contradiction

end PddEvolution.TranscriptTest
