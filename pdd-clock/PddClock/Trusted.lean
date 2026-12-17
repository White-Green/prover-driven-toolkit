import PddClock.Runtime

namespace PddClock.Trusted

open PddClock.Service

structure Model where
  read : State → Nat → Nat
  utc : State → Nat → Nat

def WithinBound (cfg : RuntimeConfig) (observed utc : Nat) : Prop :=
  ∀ bound, cfg.assumedMaximumAbsoluteErrorSeconds = some bound →
    absoluteDifference observed utc ≤ bound

structure Laws (cfg : RuntimeConfig) (m : Model) : Prop where
  reading : ∀ s raw, m.read s raw = normalizeReading s.lastUnixSeconds raw
  accuracy : ∀ s raw, WithinBound cfg (m.read s raw) (m.utc s raw)

def reference : Model :=
  let read := fun (s : State) raw => normalizeReading s.lastUnixSeconds raw
  ⟨read, read⟩

theorem reference_laws (cfg : RuntimeConfig) : Laws cfg reference := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro s raw bound _
  simp [reference, absoluteDifference]

abbrev NativeWorld := Void IO.RealWorld

/-- The installed clock maps host observations and the mutable interpreter to one model. -/
structure HostView where
  state : Runtime.Interpreter → NativeWorld → State
  utc : NativeWorld → Nat

structure Realizes (v : HostView) (m : Model) (cfg : RuntimeConfig) : Prop where
  fresh : ∀ w i w', Runtime.Interpreter.open cfg w = EST.Out.ok i w' →
    v.state i w' = initialState
  configuredFresh : ∀ w (i : Runtime.ConfiguredInterpreter cfg) w',
    Runtime.ConfiguredInterpreter.openResult cfg w = EST.Out.ok (Except.ok i) w' →
    v.state i.interpreter w' = initialState
  observation : ∀ (i : Runtime.Interpreter) w a w', i.profile = cfg.profile →
    i.fallibleHandler.run .unixSeconds w = EST.Out.ok (Except.ok a) w' →
    ∃ raw, a = m.read (v.state i w) raw ∧ v.utc w = m.utc (v.state i w) raw ∧
      v.state i w' = { lastUnixSeconds := some a }

theorem native_refines {cfg v m} (laws : Laws cfg m) (host : Realizes v m cfg)
    (i : Runtime.Interpreter) w a w' (configured : i.profile = cfg.profile)
    (ran : i.fallibleHandler.run .unixSeconds w = EST.Out.ok (Except.ok a) w') :
    (∃ events, OperationStep .unixSeconds (v.state i w) a (v.state i w') events) ∧
      WithinBound cfg a (v.utc w) := by
  obtain ⟨raw, observed, utc, state⟩ := host.observation i w a w' configured ran
  constructor
  · rw [state]
    exact ⟨_, .unixSeconds _ raw a (observed.trans (laws.reading _ _))⟩
  · rw [observed, utc]
    exact laws.accuracy _ _

end PddClock.Trusted
