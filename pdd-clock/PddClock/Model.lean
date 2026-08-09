import Std

namespace PddClock

inductive Source where
  | systemUtc
  | named (provider : String)
deriving DecidableEq, Repr

inductive RollbackPolicy where
  | clampToLastObservation
deriving DecidableEq, Repr

/--
`resolutionSeconds` is a provider capability. `maximumAbsoluteErrorSeconds` is
an operational assumption about synchronization with UTC and is audited
separately from the executable clock implementation.
-/
structure RuntimeProfile where
  source : Source
  resolutionSeconds : Nat
  maximumAbsoluteErrorSeconds : Option Nat
  rollbackPolicy : RollbackPolicy
  monotonicObservations : Bool
deriving DecidableEq, Repr

def RuntimeProfile.Valid (profile : RuntimeProfile) : Prop :=
  profile.resolutionSeconds > 0
  ∧ profile.monotonicObservations = true

instance (profile : RuntimeProfile) : Decidable profile.Valid := by
  unfold RuntimeProfile.Valid
  infer_instance

structure RuntimeConfig where
  assumedMaximumAbsoluteErrorSeconds : Option Nat := none
deriving DecidableEq, Repr

def RuntimeConfig.profile (config : RuntimeConfig) : RuntimeProfile :=
  { source := .systemUtc
    resolutionSeconds := 1
    maximumAbsoluteErrorSeconds :=
      config.assumedMaximumAbsoluteErrorSeconds
    rollbackPolicy := .clampToLastObservation
    monotonicObservations := true }

def nativeRuntimeProfile : RuntimeProfile :=
  RuntimeConfig.profile {}

structure RuntimeRequirements where
  acceptedSources : List Source
  maximumResolutionSeconds : Nat
  maximumAbsoluteErrorSeconds : Option Nat := none
  requireMonotonicObservations : Bool := true
deriving DecidableEq, Repr

def RuntimeProfile.meetsBool
    (profile : RuntimeProfile)
    (requirements : RuntimeRequirements) : Bool :=
  requirements.acceptedSources.contains profile.source
  && profile.resolutionSeconds > 0
  && profile.resolutionSeconds <= requirements.maximumResolutionSeconds
  && (!requirements.requireMonotonicObservations ||
      profile.monotonicObservations)
  && match requirements.maximumAbsoluteErrorSeconds,
      profile.maximumAbsoluteErrorSeconds with
    | none, _ => true
    | some requiredMaximum, some actualMaximum =>
        actualMaximum <= requiredMaximum
    | some _, none => false

def RuntimeProfile.Meets
    (profile : RuntimeProfile)
    (requirements : RuntimeRequirements) : Prop :=
  profile.meetsBool requirements = true

instance
    (profile : RuntimeProfile)
    (requirements : RuntimeRequirements) :
    Decidable (profile.Meets requirements) := by
  unfold RuntimeProfile.Meets
  infer_instance

def absoluteDifference (left right : Nat) : Nat :=
  if left <= right then right - left else left - right

end PddClock
