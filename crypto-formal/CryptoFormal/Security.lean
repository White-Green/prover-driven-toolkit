import Std

namespace CryptoFormal

abbrev SecurityParameter := Nat

def ValidProbability (probability : Rat) : Prop :=
  0 ≤ probability ∧ probability ≤ 1

structure Probability where
  value : Rat
  valid : ValidProbability value

/-- A finitely additive probability measure over predicates on outcomes. -/
structure ProbabilityMeasure (Outcome : Type) where
  probability : (Outcome -> Prop) -> Probability
  congruent :
    ∀ left right,
      (∀ outcome, left outcome ↔ right outcome) ->
        (probability left).value = (probability right).value
  empty :
    (probability fun _ => False).value = 0
  universal :
    (probability fun _ => True).value = 1
  disjointUnion :
    ∀ left right,
      (∀ outcome, ¬(left outcome ∧ right outcome)) ->
        (probability fun outcome => left outcome ∨ right outcome).value =
          (probability left).value + (probability right).value

/--
The standard inverse-polynomial characterization. Concrete cryptographic
packages may prove a tighter bound, but PDD applications consume this common
interface.
-/
def Negligible (bound : SecurityParameter -> Rat) : Prop :=
  ∀ exponent : Nat,
    0 < exponent ->
    ∃ threshold : Nat,
      ∀ parameter : Nat,
        threshold ≤ parameter ->
        bound parameter ≤ 1 / ((parameter : Rat) ^ exponent)

structure SecurityGame where
  Adversary : Type
  /--
  A concrete cost semantics defines admissibility, normally as probabilistic
  polynomial time. The reviewed game fixes this predicate.
  -/
  admissible : SecurityParameter -> Adversary -> Prop
  Experiment : Type
  distribution :
    Adversary -> SecurityParameter -> ProbabilityMeasure Experiment
  wins : Adversary -> SecurityParameter -> Experiment -> Prop

def SecurityGame.advantage
    (game : SecurityGame)
    (adversary : game.Adversary)
    (parameter : SecurityParameter)
    : Probability :=
  (game.distribution adversary parameter).probability
    (game.wins adversary parameter)

/--
A certificate uses one adversary-independent negligible envelope. It is not an
axiom: a concrete cryptographic implementation or imported proof artifact must
construct this value.
-/
structure AdvantageCertificate (game : SecurityGame) where
  bound : SecurityParameter -> Rat
  negligible : Negligible bound
  sound :
    ∀ adversary parameter,
      game.admissible parameter adversary ->
      (game.advantage adversary parameter).value ≤ bound parameter

def ComputationallySecure (game : SecurityGame) : Prop :=
  Nonempty (AdvantageCertificate game)

end CryptoFormal
